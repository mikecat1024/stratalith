//! Node-scoped character identities and boundaries for live and saved selections.
use super::operation_format::{
    read_element_id, read_flag, read_operation_id, write_element_id, write_operation_id,
};
use super::{MappedDocument, NodeEdit, NodeMap, Replica};
use crate::{Affinity, Document, NodeId, NodeKind, TextBlockPosition};
use deltalith_replica::text::{ElementId, OperationId};
use std::collections::{BTreeMap, HashMap};
use std::ops::Range;
use stratalith_codec::{Reader, Writer};
use stratalith_document::{CursorKind, PositionError, TextBlock};

#[derive(Clone, Copy, Debug, PartialEq)]
enum Side {
    Before,
    After,
}

#[derive(Clone, Copy, Debug, PartialEq)]
enum Target {
    Character {
        node: OperationId,
        id: ElementId,
        side: Side,
        at_edge: bool,
    },
    Boundary {
        node: OperationId,
        side: Side,
    },
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub(crate) struct Endpoint {
    session: SessionId,
    block: OperationId,
    target: Target,
    affinity: Affinity,
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub(super) struct SessionId(usize);

impl Default for SessionId {
    fn default() -> Self {
        use std::sync::atomic::{AtomicUsize, Ordering};
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        Self(
            NEXT.fetch_update(Ordering::Relaxed, Ordering::Relaxed, |id| id.checked_add(1))
                .expect("editor session IDs exhausted"),
        )
    }
}

type Character = (OperationId, ElementId);

/// Two equally long ID ranges describe the same scalars across a relocation.
/// The forward index maps an original to its copy. The backward index maps the copy to the original.
#[derive(Clone, Copy)]
struct Correspondence {
    from: Character,
    to: Character,
    last_offset: u32,
}

impl Correspondence {
    fn destination_of(&self, source: Character) -> Option<Character> {
        let offset = source.1.character.checked_sub(self.from.1.character)?;
        (source.0 == self.from.0
            && source.1.insertion == self.from.1.insertion
            && offset <= self.last_offset)
            .then(|| {
                (
                    self.to.0,
                    ElementId {
                        character: self.to.1.character + offset,
                        ..self.to.1
                    },
                )
            })
    }
}

#[derive(Default)]
pub(super) struct Relocations {
    // Index by leaf and insertion, to avoid scanning unrelated text or edits.
    forward: BTreeMap<(OperationId, OperationId), Vec<Correspondence>>,
    backward: BTreeMap<(OperationId, OperationId), Vec<Correspondence>>,
}

impl Relocations {
    pub(super) fn record_patch_relocations(&mut self, id: OperationId, edits: &[NodeEdit]) {
        for edit in edits {
            if let NodeEdit::Relocate {
                from,
                to,
                source,
                offset,
            } = edit
            {
                let link = Correspondence {
                    from: (*from, source.first),
                    to: (
                        *to,
                        ElementId {
                            insertion: id,
                            character: *offset,
                        },
                    ),
                    last_offset: source.last - source.first.character,
                };
                self.forward
                    .entry((*from, source.first.insertion))
                    .or_default()
                    .push(link);
                self.backward
                    .entry((*to, id))
                    .or_default()
                    .push(Correspondence {
                        from: link.to,
                        to: link.from,
                        ..link
                    });
            }
        }
    }

    fn resolve_character(&self, mut at: Character, undone: &super::UndoState) -> Character {
        // Start at the exact copy selected by the user. Two concurrent splits
        // can create distinct, independently selectable copies of a suffix.
        while undone.is_undone(&at.1.insertion)
            && let Some(previous) = self
                .backward
                .get(&(at.0, at.1.insertion))
                .and_then(|ranges| ranges.iter().find_map(|r| r.destination_of(at)))
        {
            at = previous;
        }
        while let Some(next) = self
            .forward
            .get(&(at.0, at.1.insertion))
            .and_then(|ranges| {
                ranges
                    .iter()
                    .filter(|r| !undone.is_undone(&r.to.1.insertion))
                    .filter_map(|r| r.destination_of(at))
                    .max_by_key(|(_, id)| (id.insertion.sequence, id.insertion))
            })
        {
            at = next;
        }
        at
    }
}

fn supports_replicated_text(kind: &NodeKind) -> bool {
    matches!(
        kind,
        NodeKind::Text(_) | NodeKind::Code(_) | NodeKind::CodeBlock(_)
    )
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub(crate) struct BlockAnchor {
    session: SessionId,
    node: OperationId,
}

impl BlockAnchor {
    #[cfg(feature = "collaboration")]
    pub(crate) fn in_session(self, replica: &Replica) -> Self {
        Self {
            session: replica.session,
            ..self
        }
    }

    pub(crate) fn write(self, out: &mut Writer) {
        write_operation_id(out, self.node);
    }
}

impl Endpoint {
    #[cfg(feature = "collaboration")]
    pub(crate) fn in_session(self, replica: &Replica) -> Self {
        Self {
            session: replica.session,
            ..self
        }
    }

    pub(crate) fn write(self, out: &mut Writer) {
        write_operation_id(out, self.block);
        out.write_u8(u8::from(self.affinity == Affinity::Upstream));
        let side = match self.target {
            Target::Boundary { node, side } => {
                out.write_u8(0);
                write_operation_id(out, node);
                side
            }
            Target::Character {
                node,
                id,
                side,
                at_edge,
            } => {
                out.write_u8(1);
                write_operation_id(out, node);
                write_element_id(out, id);
                out.write_u8(u8::from(at_edge));
                side
            }
        };
        out.write_u8(u8::from(side == Side::After));
    }
}

impl Replica {
    pub(crate) fn read_block(&self, input: &mut Reader<'_>) -> Result<BlockAnchor, &'static str> {
        Ok(BlockAnchor {
            session: self.session,
            node: read_operation_id(input)?,
        })
    }

    pub(crate) fn read_endpoint(&self, input: &mut Reader<'_>) -> Result<Endpoint, &'static str> {
        let block = read_operation_id(input)?;
        let affinity = if read_flag(input)? {
            Affinity::Upstream
        } else {
            Affinity::Downstream
        };
        let character = read_flag(input)?;
        let node = read_operation_id(input)?;
        let side = |input: &mut Reader<'_>| -> Result<Side, &'static str> {
            Ok(if read_flag(input)? {
                Side::After
            } else {
                Side::Before
            })
        };
        let target = if character {
            Target::Character {
                node,
                id: read_element_id(input)?,
                at_edge: read_flag(input)?,
                side: side(input)?,
            }
        } else {
            Target::Boundary {
                node,
                side: side(input)?,
            }
        };
        Ok(Endpoint {
            session: self.session,
            block,
            affinity,
            target,
        })
    }

    pub(crate) fn track_block(&self, id: NodeId) -> BlockAnchor {
        BlockAnchor {
            session: self.session,
            node: self.ids.shared[&id],
        }
    }

    pub(crate) fn resolve_block(&self, anchor: BlockAnchor) -> Result<NodeId, PositionError> {
        if self.session != anchor.session {
            return Err(PositionError::ForeignEndpoint);
        }
        self.ids
            .local_id(anchor.node)
            .ok_or(PositionError::InvalidBlockSelection)
    }

    pub(crate) fn owns_endpoint(&self, endpoint: Endpoint) -> bool {
        self.session == endpoint.session
    }

    pub(crate) fn anchor_for_position(
        &self,
        mapped: MappedDocument<'_>,
        pos: TextBlockPosition,
    ) -> Endpoint {
        let MappedDocument { document: doc, ids } = mapped;
        let point = pos.to_node_position(doc).expect("valid selection");
        let local = point.node();
        let node = ids.shared[&local];
        let offset = point.node_offset();
        let upstream = pos.affinity == Affinity::Upstream;
        let text = self
            .texts
            .get(&node)
            .filter(|_| supports_replicated_text(doc.node(local).unwrap().kind()));
        let target = if let Some(text) = text
            && text.visible_len() > 0
        {
            let len = text.visible_len();
            let at_edge = if upstream { offset == 0 } else { offset == len };
            let after = upstream != at_edge;
            let index = if after { offset - 1 } else { offset };
            let id = text.element_at(index).expect("live scalar");

            Target::Character {
                node,
                id,
                side: if after { Side::After } else { Side::Before },
                at_edge,
            }
        } else {
            let empty =
                local == pos.block || supports_replicated_text(doc.node(local).unwrap().kind());
            let after = if empty { !upstream } else { offset != 0 };
            Target::Boundary {
                node,
                side: if after { Side::After } else { Side::Before },
            }
        };
        Endpoint {
            session: self.session,
            block: ids.shared[&pos.block],
            target,
            affinity: pos.affinity,
        }
    }

    pub(crate) fn resolve_endpoint(&self, doc: &Document, endpoint: Endpoint) -> TextBlockPosition {
        let at = |block, offset| TextBlockPosition {
            block,
            offset,
            affinity: endpoint.affinity,
        };
        match endpoint.target {
            Target::Character {
                node,
                id,
                side,
                at_edge,
            } => {
                let (key, id) = self.relocations.resolve_character((node, id), &self.undone);
                if let Some(leaf) = self.ids.local_id(key)
                    && supports_replicated_text(doc.node(leaf).unwrap().kind())
                    && let Ok(location) = doc.offset_in_text_block(leaf)
                {
                    let text = &self.texts[&key];
                    let offset = match (at_edge && key == node, side) {
                        (true, Side::Before) => 0,
                        (true, Side::After) => text.visible_len(),
                        (false, side) => {
                            let range = text
                                .visible_range_of(id)
                                .expect("anchor refers to an observed scalar");
                            match side {
                                Side::Before => range.start,
                                Side::After => range.end,
                            }
                        }
                    };
                    return at(location.block, location.offset + offset);
                }
            }
            Target::Boundary { node, side } => {
                if let Some(id) = self.ids.local_id(node) {
                    if let Ok(block) = TextBlock::new(doc, id) {
                        return at(
                            id,
                            if side == Side::After {
                                block.cursor_len()
                            } else {
                                0
                            },
                        );
                    }
                    if let Some(node) = doc.node(id)
                        && let Ok(kind) = CursorKind::try_from(node.kind())
                        && let Ok(location) = doc.offset_in_text_block(id)
                    {
                        return at(
                            location.block,
                            match side {
                                Side::Before => location.offset,
                                Side::After => location.offset + usize::from(kind.cursor_len()),
                            },
                        );
                    }
                }
            }
        }
        // A deleted target collapses to the corresponding edge of its old
        // block. If the entire block disappeared, use the first editable one.
        let block = self
            .ids
            .local_id(endpoint.block)
            .and_then(|id| TextBlock::new(doc, id).ok())
            .or_else(|| {
                doc.walk()
                    .find_map(|node| TextBlock::new(doc, node.id()).ok())
            })
            .expect("replica has a caret destination");
        at(
            block.node().id(),
            if endpoint.affinity == Affinity::Upstream {
                0
            } else {
                block.cursor_len()
            },
        )
    }
}

struct CopiedRun {
    from: NodeId,
    to: NodeId,
    source: Range<usize>,
    destination: Range<usize>,
}

#[derive(Default)]
pub(super) struct CopiedSuffix {
    runs: Vec<CopiedRun>,
    // Repeated scalars compare equal. Bound the diff so that a move always
    // deletes the observed originals and inserts their replacements.
    pub(super) removed: HashMap<NodeId, Range<usize>>,
    pub(super) inserted: HashMap<NodeId, Range<usize>>,
}

fn leaf_ranges_in_suffix(
    block: &TextBlock<'_>,
    offset: usize,
) -> impl Iterator<Item = (NodeId, Range<usize>, usize)> {
    let mut base = 0;
    block.cursor_walk().filter_map(move |node| {
        let len = usize::from(node.cursor_len());
        let end = base + len;
        let local = offset.saturating_sub(base).min(len);
        let relative = base.saturating_sub(offset)..end.saturating_sub(offset);
        base = end;
        (!relative.is_empty()).then_some((node.id(), relative, local))
    })
}

impl CopiedSuffix {
    pub(super) fn between(
        old: &Document,
        old_suffix_start: TextBlockPosition,
        new: &Document,
        new_suffix_start: TextBlockPosition,
    ) -> Result<Self, PositionError> {
        let mut result = Self::default();
        let source = TextBlock::new(old, old_suffix_start.block)?;
        let destination = TextBlock::new(new, new_suffix_start.block)?;
        let mut sources = leaf_ranges_in_suffix(&source, old_suffix_start.offset).peekable();
        for (to, dest, base) in leaf_ranges_in_suffix(&destination, new_suffix_start.offset) {
            while let Some((from, src, source_base)) = sources.peek() {
                if src.start >= dest.end {
                    break;
                }
                let left = src.start.max(dest.start);
                let right = src.end.min(dest.end);
                if left < right
                    && *from != to
                    && supports_replicated_text(old.node(*from).unwrap().kind())
                    && supports_replicated_text(new.node(to).unwrap().kind())
                {
                    let source =
                        source_base + (left - src.start)..source_base + (right - src.start);
                    let destination = base + (left - dest.start)..base + (right - dest.start);
                    result
                        .removed
                        .entry(*from)
                        .and_modify(|r| r.end = source.end)
                        .or_insert_with(|| source.clone());
                    result
                        .inserted
                        .entry(to)
                        .and_modify(|r| r.end = destination.end)
                        .or_insert_with(|| destination.clone());
                    result.runs.push(CopiedRun {
                        from: *from,
                        to,
                        source,
                        destination,
                    });
                }
                if src.end > dest.end {
                    break;
                }
                sources.next();
            }
        }
        Ok(result)
    }

    pub(super) fn append_relocation_edits(
        &self,
        replica: &Replica,
        before: &NodeMap,
        ids: &NodeMap,
        insertion_starts: &HashMap<NodeId, usize>,
        edits: &mut Vec<NodeEdit>,
    ) {
        for run in &self.runs {
            let from = before.shared[&run.from];
            let to = ids.shared[&run.to];
            if from == to {
                continue;
            }
            let spans = replica.texts[&from]
                .element_spans(run.source.clone())
                .expect("staged suffix is visible");
            let mut offset = run.destination.start - insertion_starts[&run.to];
            for span in spans {
                let len = (span.last - span.first.character) as usize + 1;
                edits.push(NodeEdit::Relocate {
                    from,
                    to,
                    source: span,
                    offset: offset as u32,
                });
                offset += len;
            }
        }
    }
}
