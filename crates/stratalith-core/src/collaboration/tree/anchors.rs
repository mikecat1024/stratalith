//! Node-scoped character identities and boundaries for live and saved selections.
mod endpoint;
mod side;

use endpoint::Target;
pub(crate) use endpoint::{Anchor, Endpoint, SessionId};

use super::{MappedDocument, NodeEdit, NodeMap, Replica};
use crate::collaboration::{ElementId, OperationId};
use crate::{Affinity, Document, NodeId, TextBlockPosition};
use side::{Side, supports_replicated_text};
use std::collections::{BTreeMap, HashMap};
use std::ops::Range;
use std::sync::atomic::{AtomicUsize, Ordering};
use stratalith_document::{CursorKind, PositionError, TextBlock};

impl SessionId {
    pub(super) fn try_new() -> Result<Self, PositionError> {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        Self::issue(&NEXT)
    }

    // Retained handles outlive editors. Reserve usize::MAX as a permanent
    // exhaustion marker so a new editor can never reuse a previous session.
    fn issue(next: &AtomicUsize) -> Result<Self, PositionError> {
        next.try_update(Ordering::Relaxed, Ordering::Relaxed, Self::successor)
            .map(Self)
            .map_err(|_| PositionError::SessionExhausted)
    }
}

#[test]
fn exhausted_sessions_never_wrap_or_reuse_an_id() {
    let next = AtomicUsize::new(usize::MAX - 1);
    assert_eq!(SessionId::issue(&next).unwrap(), SessionId(usize::MAX - 1));
    for _ in 0..2 {
        assert!(matches!(
            SessionId::issue(&next),
            Err(PositionError::SessionExhausted)
        ));
        assert_eq!(next.load(Ordering::Relaxed), usize::MAX);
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

impl Replica {
    pub(crate) fn anchor_for_position(
        &self,
        mapped: MappedDocument<'_>,
        pos: TextBlockPosition,
    ) -> Anchor {
        let MappedDocument { document: doc, ids } = mapped;
        let point = pos.to_node_position(doc).expect("valid selection");
        let local = point.node();
        let (block, node) = ids.anchor_keys(pos.block, local);
        let text = self.effects.texts.get(&node);
        let len = text.map_or(0, |text| text.visible_len());
        let kind = doc.node(local).unwrap().kind();
        let address = side::address(pos, local, kind, point.node_offset(), len);
        Anchor::bind(block, node, address, |index| {
            text.and_then(|text| text.element_at(index))
        })
    }

    pub(crate) fn resolve_endpoint(&self, doc: &Document, endpoint: Endpoint) -> (NodeId, usize) {
        match endpoint.anchor.target {
            Target::Character {
                node,
                id,
                side,
                at_edge,
            } => {
                let (key, id) = self.relocations.resolve_character((node, id), &self.effects.undone);
                if let Some(leaf) = self.ids.local_id(key)
                    && supports_replicated_text(doc.node(leaf).unwrap().kind())
                    && let Ok(location) = doc.offset_in_text_block(leaf)
                {
                    let text = &self.effects.texts[&key];
                    let offset = if at_edge && key == node {
                        side::pick(side, 0, text.visible_len())
                    } else {
                        let range = text
                            .visible_range_of(id)
                            .expect("anchor refers to an observed scalar");
                        side::pick(side, range.start, range.end)
                    };
                    return side::compose(location, offset);
                }
            }
            Target::Boundary { node, side } => {
                if let Some(id) = self.ids.local_id(node) {
                    if let Ok(block) = TextBlock::new(doc, id) {
                        return (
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
                        let offset = match side {
                            Side::Before => 0,
                            Side::After => usize::from(kind.cursor_len()),
                        };
                        return side::compose(location, offset);
                    }
                }
            }
        }
        // A deleted target collapses to the corresponding edge of its old
        // block. If the entire block disappeared, use the first editable one.
        let block = self
            .ids
            .local_id(endpoint.anchor.block)
            .and_then(|id| TextBlock::new(doc, id).ok())
            .or_else(|| {
                doc.walk()
                    .find_map(|node| TextBlock::new(doc, node.id()).ok())
            })
            .expect("replica has a caret destination");
        (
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
    ) -> Result<(), PositionError> {
        for run in &self.runs {
            let from = before.required(run.from)?;
            let to = ids.required(run.to)?;
            if from == to {
                continue;
            }
            let spans = replica.effects.texts.get(&from)
                .ok_or(PositionError::UnrepresentableDocument)?
                .element_spans(run.source.clone())
                .ok_or(PositionError::UnrepresentableDocument)?;
            let mut offset = run.destination.start
                .checked_sub(*insertion_starts.get(&run.to).ok_or(PositionError::UnrepresentableDocument)?)
                .ok_or(PositionError::UnrepresentableDocument)?;
            for span in spans {
                let len = u64::from(span.last) + 1 - u64::from(span.first.character);
                edits.push(NodeEdit::Relocate {
                    from,
                    to,
                    source: span,
                    offset: u32::try_from(offset).map_err(|_| PositionError::UnrepresentableDocument)?,
                });
                let len = usize::try_from(len).map_err(|_| PositionError::UnrepresentableDocument)?;
                offset = offset.checked_add(len).ok_or(PositionError::UnrepresentableDocument)?;
            }
        }
        Ok(())
    }
}
