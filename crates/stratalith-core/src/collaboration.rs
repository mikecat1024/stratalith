//! Replicated edits to document trees and Unicode text.
//! Resolve offsets on the originating replica, then deliver the same operation
//! to each peer. Undo and redo address the original operation by ID.
//!
//! A patch addresses nodes by their creating operation. Arena IDs stay local.
//! Structural writes are replayed in Lamport order; child lists retain hidden
//! siblings as insertion anchors. Each editable leaf has its own text CRDT.

mod anchors;
#[cfg(feature = "collaboration")]
mod session;
#[cfg(feature = "collaboration")]
pub use session::{DocumentSession, execute, share};
#[cfg(any(feature = "collaboration", test))]
mod operation_format;

use crate::{
    Document, Edit, EditError, EditorError, NodeId, NodeKind, PositionError, TextBlockPosition,
    Transaction,
};
pub(crate) use anchors::{BlockAnchor, Endpoint};
use anchors::{CopiedSuffix, Relocations};
use deltalith_crdt::LamportClock;
pub use deltalith_replica::operation_log::ApplyOutcome;
use deltalith_replica::operation_log::{OperationLog, RecordError};
pub use deltalith_replica::text::ApplyError;
use deltalith_replica::text::{
    ElementSpan, OperationId, TextEdit, TextOperation, TextReplica, TextSplice,
};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use stratalith_document::{DocumentError, ProjectedDocument, kind};

const ROOT_PARAGRAPH: OperationId = OperationId {
    writer: [0; 16],
    sequence: 0,
    operation: 0,
};
const CARET_PARAGRAPH: OperationId = OperationId {
    operation: 2,
    ..ROOT_PARAGRAPH
};
const FIRST_TEXT: OperationId = OperationId {
    operation: 1,
    ..ROOT_PARAGRAPH
};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DocumentOperation {
    pub(crate) id: OperationId,
    /// The most recent observed update from each writer at the origin.
    dependencies: Vec<OperationId>,
    edit: DocumentEdit,
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum DocumentEdit {
    Patch(Vec<NodeEdit>),
    SetUndone {
        targets: Vec<OperationId>,
        undone: bool,
    },
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum NodeEdit {
    Kind {
        node: OperationId,
        kind: NodeKind,
    },
    Place {
        node: OperationId,
        parent: Option<OperationId>,
        after: Option<OperationId>,
    },
    Remove(OperationId),
    /// The source scalars were copied into this patch’s insertion at `offset` in `to`.
    Relocate {
        from: OperationId,
        to: OperationId,
        source: ElementSpan,
        offset: u32,
    },
    Text {
        node: OperationId,
        edit: TextEdit,
    },
}

fn node_text_mut(kind: &mut NodeKind) -> Option<&mut String> {
    match kind {
        NodeKind::CodeBlock(kind::CodeBlock { code, .. })
        | NodeKind::Text(kind::Text(code))
        | NodeKind::Code(kind::Code(code)) => Some(code),
        _ => None,
    }
}

fn text_replacement_splice(
    old: &str,
    new: &str,
    removed: Option<&std::ops::Range<usize>>,
    inserted: Option<&std::ops::Range<usize>>,
) -> TextSplice {
    let prefix = old
        .chars()
        .zip(new.chars())
        .take(
            removed
                .into_iter()
                .chain(inserted)
                .map(|r| r.start)
                .min()
                .unwrap_or(usize::MAX),
        )
        .take_while(|(a, b)| a == b)
        .count();
    let old_len = old.chars().count();
    let new_len = new.chars().count();
    let suffix = old
        .chars()
        .rev()
        .zip(new.chars().rev())
        .take(
            (old_len.min(new_len) - prefix)
                .min(removed.map_or(old_len, |r| old_len - r.end))
                .min(inserted.map_or(new_len, |r| new_len - r.end)),
        )
        .take_while(|(a, b)| a == b)
        .count();
    TextSplice {
        range: prefix..old_len - suffix,
        insert: new
            .chars()
            .skip(prefix)
            .take(new_len - prefix - suffix)
            .collect(),
    }
}

#[derive(Clone, Default)]
pub(crate) struct NodeMap {
    shared: HashMap<NodeId, OperationId>,
    local: HashMap<OperationId, NodeId>,
}

impl NodeMap {
    pub(crate) fn project(&self, doc: Document) -> ProjectedDocument<OperationId> {
        ProjectedDocument::new(doc, |id| self.shared.get(&id).copied())
            .expect("each initial node has its own shared key")
    }

    fn insert(&mut self, local: NodeId, shared: OperationId) {
        self.shared.insert(local, shared);
        self.local.insert(shared, local);
    }

    fn local_id(&self, shared: OperationId) -> Option<NodeId> {
        self.local.get(&shared).copied()
    }
}

/// Local coordinates and their shared identities from the same command preview or live tree.
#[derive(Clone, Copy)]
pub(crate) struct MappedDocument<'a> {
    document: &'a Document,
    ids: &'a NodeMap,
}

impl<'a> MappedDocument<'a> {
    pub(crate) fn new(document: &'a Document, ids: &'a NodeMap) -> Self {
        Self { document, ids }
    }
}

type UndoState = deltalith_replica::undo::UndoneGroups<OperationId, (u64, OperationId)>;

#[derive(Default)]
pub(crate) struct Replica {
    session: anchors::SessionId,
    log: OperationLog<OperationId, DocumentOperation>,
    heads: BTreeMap<[u8; 16], OperationId>,
    // Structural replay reads only these patches, in Lamport order.
    structural_ops: BTreeSet<(u64, OperationId)>,
    texts: BTreeMap<OperationId, TextReplica>,
    known_nodes: HashSet<OperationId>,
    relocations: Relocations,
    undone: UndoState,
    pub(crate) ids: NodeMap,
    #[cfg(test)]
    pub(crate) document_updates: Vec<OperationId>,
}

fn validate_patch_and_collect_created_node_ids(
    id: OperationId,
    edits: &[NodeEdit],
    log: &OperationLog<OperationId, DocumentOperation>,
    known: &HashSet<OperationId>,
    texts: &BTreeMap<OperationId, TextReplica>,
) -> Result<HashSet<OperationId>, ApplyError> {
    let created: HashSet<_> = edits
        .iter()
        .filter_map(|edit| match edit {
            // A peer can receive the first text while its paragraph is hidden.
            // Reserve its key before a local ID is assigned.
            NodeEdit::Kind { node, .. }
            | NodeEdit::Place { node, .. }
            | NodeEdit::Text { node, .. }
                if *node == FIRST_TEXT && !known.contains(node) =>
            {
                Some(*node)
            }
            NodeEdit::Kind { node, .. }
                if node.operation != 0
                    && node.sequence == id.sequence
                    && node.writer == id.writer =>
            {
                Some(*node)
            }
            _ => None,
        })
        .collect();
    let check_reference = |node: OperationId| {
        if [ROOT_PARAGRAPH, FIRST_TEXT, CARET_PARAGRAPH].contains(&node)
            || created.contains(&node)
            || known.contains(&node)
        {
            return Ok(());
        }
        let creator = OperationId {
            operation: 0,
            ..node
        };
        if creator != id && log.get(&creator).is_none() {
            return Err(ApplyError::MissingDependency(creator));
        }
        Err(ApplyError::ConflictingOperation(node))
    };
    let mut text_nodes = HashSet::new();
    let empty = TextReplica::default();
    for edit in edits {
        match edit {
            NodeEdit::Kind { node, kind } => {
                check_reference(*node)?;
                if matches!(kind,NodeKind::Code(kind::Code(body))|NodeKind::Text(kind::Text(body))|NodeKind::CodeBlock(kind::CodeBlock{code:body,..}) if !body.is_empty())
                {
                    return Err(ApplyError::ConflictingOperation(id));
                }
            }
            NodeEdit::Remove(node) => check_reference(*node)?,
            NodeEdit::Relocate {
                from,
                to,
                source,
                offset,
            } => {
                check_reference(*from)?;
                check_reference(*to)?;
                let destination_last = source
                    .last
                    .checked_sub(source.first.character)
                    .and_then(|length_minus_one| offset.checked_add(length_minus_one));
                let copied = edits.iter().any(|edit| {
                    let NodeEdit::Text {
                        node,
                        edit: TextEdit::Replace { text, .. },
                    } = edit
                    else {
                        return false;
                    };
                    node == to
                        && destination_last
                            .is_some_and(|last| (last as usize) < text.chars().count())
                });
                let removed = edits.iter().any(|edit| {
                    let NodeEdit::Text {
                        node,
                        edit: TextEdit::Replace { deletes, .. },
                    } = edit
                    else {
                        return false;
                    };
                    node == from
                        && deletes.iter().any(|span| {
                            span.first.insertion == source.first.insertion
                                && span.first.character <= source.first.character
                                && span.last >= source.last
                        })
                });
                if from == to
                    || source.first.insertion.sequence >= id.sequence
                    || !copied
                    || !removed
                {
                    return Err(ApplyError::ConflictingOperation(id));
                }
            }
            NodeEdit::Place {
                node,
                parent,
                after,
            } => {
                check_reference(*node)?;
                for reference in parent.iter().chain(after) {
                    check_reference(*reference)?;
                    if reference == node {
                        return Err(ApplyError::ConflictingOperation(id));
                    }
                }
            }
            NodeEdit::Text { node, edit } => {
                check_reference(*node)?;
                if !text_nodes.insert(node) {
                    return Err(ApplyError::ConflictingOperation(id));
                }
                texts
                    .get(node)
                    .unwrap_or(&empty)
                    .validate_replace(id, edit)?;
            }
        }
    }
    Ok(created)
}

impl Replica {
    pub(crate) fn from_document(
        document: &Document,
        clock: &mut LamportClock,
    ) -> Result<Self, PositionError> {
        let mut replica = Self::default();
        let first = document.blocks()[0];
        let starts_with_paragraph =
            document.node(first).unwrap().kind() == &NodeKind::Paragraph(kind::Paragraph);
        // Every replica already has the same empty root paragraph. Reuse
        // its identity when possible so an empty document needs no seed.
        if starts_with_paragraph {
            replica.ids.insert(first, ROOT_PARAGRAPH);
        }
        let id = OperationId {
            sequence: 1,
            ..ROOT_PARAGRAPH
        };
        let (mut seed, initial_node_ids) = replica.prepare_local_patch(
            id,
            MappedDocument::new(&Document::new(), &replica.ids),
            document,
            None,
            None,
        )?;
        if let DocumentEdit::Patch(edits) = &mut seed.edit {
            if starts_with_paragraph {
                edits.retain(|edit| {
                    !matches!(
                        edit,
                        NodeEdit::Kind {
                            node: ROOT_PARAGRAPH,
                            ..
                        } | NodeEdit::Place {
                            node: ROOT_PARAGRAPH,
                            ..
                        }
                    )
                });
            } else {
                edits.push(NodeEdit::Remove(ROOT_PARAGRAPH));
            }
            if !edits.is_empty() {
                replica
                    .apply_to_replica_state(&seed)
                    .expect("valid initial AST");
                clock.observe(id.sequence);
            }
        }
        replica.ids = initial_node_ids;
        Ok(replica)
    }

    pub(crate) fn prepare_set_undone(
        &self,
        id: OperationId,
        targets: &[OperationId],
        undone: bool,
    ) -> DocumentOperation {
        self.operation_with_current_dependencies(
            id,
            DocumentEdit::SetUndone {
                targets: targets.to_vec(),
                undone,
            },
        )
    }

    pub(crate) fn operations(&self) -> &[DocumentOperation] {
        self.log.records()
    }

    fn operation_with_current_dependencies(
        &self,
        id: OperationId,
        edit: DocumentEdit,
    ) -> DocumentOperation {
        DocumentOperation {
            id,
            dependencies: self.heads.values().copied().collect(),
            edit,
        }
    }

    pub(crate) fn prepare_local_splice(
        &self,
        id: OperationId,
        node: NodeId,
        splice: TextSplice,
    ) -> DocumentOperation {
        let node = self.ids.shared[&node];
        let edit = self.texts[&node]
            .prepare_replace(splice.range, splice.insert)
            .expect("validated local splice");
        self.operation_with_current_dependencies(
            id,
            DocumentEdit::Patch(vec![NodeEdit::Text { node, edit }]),
        )
    }

    pub(crate) fn prepare_local_patch(
        &self,
        id: OperationId,
        before: MappedDocument<'_>,
        new: &Document,
        splice: Option<&(NodeId, TextSplice)>,
        suffix: Option<(TextBlockPosition, TextBlockPosition)>,
    ) -> Result<(DocumentOperation, NodeMap), PositionError> {
        let MappedDocument {
            document: old,
            ids: old_ids,
        } = before;
        let mut edits = Vec::new();
        let moved = suffix
            .map(|(start, end)| CopiedSuffix::between(old, start, new, end))
            .transpose()?
            .unwrap_or_default();
        let mut insertion_starts = HashMap::new();
        // A conflict can leave only the synthetic caret paragraph. Its first
        // local edit makes the paragraph an ordinary, explicit tree member.
        if old_ids.local_id(CARET_PARAGRAPH).is_some() {
            edits.push(NodeEdit::Kind {
                node: CARET_PARAGRAPH,
                kind: NodeKind::from(kind::Paragraph),
            });
            edits.push(NodeEdit::Place {
                node: CARET_PARAGRAPH,
                parent: None,
                after: None,
            });
        }
        let mut ids = NodeMap::default();
        let mut old_locations = HashMap::new();
        let mut previous = HashMap::new();
        for node in old.walk() {
            let parent = node.parent().map(|p| old_ids.shared[&p]);
            let key = old_ids.shared[&node.id()];
            old_locations.insert(key, (parent, previous.insert(parent, key)));
        }
        previous.clear();
        for (index, node) in new.walk().enumerate() {
            let parent = node.parent().map(|key| ids.shared[&key]);
            let after = previous.get(&parent).copied();
            let canonical_text = parent == Some(ROOT_PARAGRAPH)
                && after.is_none()
                && matches!(node.kind(), NodeKind::Text(_))
                && !self.known_nodes.contains(&FIRST_TEXT);
            let key = old_ids.shared.get(&node.id()).copied().unwrap_or_else(|| {
                if canonical_text {
                    FIRST_TEXT
                } else {
                    OperationId {
                        operation: u32::try_from(index + 1).expect("AST node count fits u32"),
                        ..id
                    }
                }
            });
            previous.insert(parent, key);
            ids.insert(node.id(), key);
            let prior = old_ids.local_id(key).and_then(|local| old.node(local));
            if old_locations.get(&key) != Some(&(parent, after)) {
                edits.push(NodeEdit::Place {
                    node: key,
                    parent,
                    after,
                });
            }
            let explicit_target =
                splice.is_some_and(|(target, _)| prior.is_some_and(|p| p.id() == *target));
            let removed = prior.and_then(|n| moved.removed.get(&n.id()));
            let inserted = moved.inserted.get(&node.id());
            let moved_text = removed.is_some() || inserted.is_some();
            if !explicit_target && !moved_text && prior.is_some_and(|p| p.kind() == node.kind()) {
                continue;
            }
            let mut kind = node.kind().clone();
            let value = node_text_mut(&mut kind).map(std::mem::take);
            let old_kind = prior.map(|node| {
                let mut kind = node.kind().clone();
                node_text_mut(&mut kind).map(std::mem::take);
                kind
            });
            if old_kind.as_ref() != Some(&kind) {
                edits.push(NodeEdit::Kind { node: key, kind });
            }
            if let Some(value) = value {
                let empty = TextReplica::default();
                let text = self.texts.get(&key).unwrap_or(&empty);
                let old = text.text();
                // Some edits at a formatting boundary insert into an adjacent
                // leaf instead. Use the original range only when it describes
                // the staged result for this very leaf.
                let explicit = splice.and_then(|(target, delta)| {
                    if moved_text || Some(*target) != prior.map(|n| n.id()) {
                        return None;
                    }
                    let candidate = old
                        .chars()
                        .take(delta.range.start)
                        .chain(delta.insert.chars())
                        .chain(old.chars().skip(delta.range.end));
                    candidate.eq(value.chars()).then_some(delta)
                });
                if old != value || explicit.is_some() || moved_text {
                    let delta = explicit.cloned().unwrap_or_else(|| {
                        text_replacement_splice(&old, &value, removed, inserted)
                    });
                    if inserted.is_some() {
                        insertion_starts.insert(node.id(), delta.range.start);
                    }
                    edits.push(NodeEdit::Text {
                        node: key,
                        edit: text
                            .prepare_replace(delta.range, delta.insert)
                            .expect("valid local splice"),
                    });
                }
            }
        }
        for node in old.walk() {
            let key = old_ids.shared[&node.id()];
            if ids.local_id(key).is_none() {
                if let Some(text) = self.texts.get(&key) {
                    let len = text.visible_len();
                    edits.push(NodeEdit::Text {
                        node: key,
                        edit: text.prepare_replace(0..len, String::new()).unwrap(),
                    });
                }
                edits.push(NodeEdit::Remove(key));
            }
        }
        moved.append_relocation_edits(self, old_ids, &ids, &insertion_starts, &mut edits);
        Ok((
            self.operation_with_current_dependencies(id, DocumentEdit::Patch(edits)),
            ids,
        ))
    }

    fn apply_to_replica_state(
        &mut self,
        op: &DocumentOperation,
    ) -> Result<ApplyOutcome, ApplyError> {
        let outcome = self
            .log
            .try_record(op.id, op, |log| {
                if op.id.operation != 0 || op.id.sequence == 0 {
                    return Err(ApplyError::ConflictingOperation(op.id));
                }
                for dep in &op.dependencies {
                    if log.get(dep).is_none() {
                        return Err(ApplyError::MissingDependency(*dep));
                    }
                    if dep.sequence >= op.id.sequence {
                        return Err(ApplyError::ConflictingOperation(op.id));
                    }
                }
                match &op.edit {
                    DocumentEdit::Patch(edits) => {
                        let created = validate_patch_and_collect_created_node_ids(
                            op.id,
                            edits,
                            log,
                            &self.known_nodes,
                            &self.texts,
                        )?;
                        self.known_nodes.extend(created);
                        self.relocations.record_patch_relocations(op.id, edits);
                        for edit in edits {
                            if let NodeEdit::Text { node, edit } = edit {
                                self.texts.entry(*node).or_default().apply(&TextOperation {
                                    id: op.id,
                                    timestamp: op.id.sequence,
                                    edit: edit.clone(),
                                })?;
                            }
                        }
                    }
                    DocumentEdit::SetUndone { targets, undone } => {
                        let mut affected = HashSet::new();
                        for target in targets {
                            if target.sequence >= op.id.sequence {
                                return Err(ApplyError::ConflictingOperation(op.id));
                            }
                            let original = log
                                .get(target)
                                .ok_or(ApplyError::MissingDependency(*target))?;
                            let DocumentEdit::Patch(edits) = &original.edit else {
                                return Err(ApplyError::ConflictingOperation(op.id));
                            };
                            for edit in edits {
                                if let NodeEdit::Text { node, .. } = edit {
                                    affected.insert(*node);
                                }
                            }
                        }
                        for target in targets {
                            self.undone
                                .set_undone(*target, (op.id.sequence, op.id), *undone)
                                .expect("unique committed operation");
                        }
                        for node in affected {
                            self.texts
                                .get_mut(&node)
                                .expect("target text operation was applied")
                                .apply(&TextOperation {
                                    id: op.id,
                                    timestamp: op.id.sequence,
                                    edit: TextEdit::SetUndone {
                                        targets: targets.clone(),
                                        undone: *undone,
                                    },
                                })?;
                        }
                    }
                }
                Ok(())
            })
            .map_err(|e| match e {
                RecordError::Apply(e) => e,
                RecordError::ConflictingId => ApplyError::ConflictingOperation(op.id),
            })?;
        if outcome == ApplyOutcome::Applied
            && let DocumentEdit::Patch(edits) = &op.edit
            && edits.iter().any(|edit| {
                matches!(
                    edit,
                    NodeEdit::Kind { .. } | NodeEdit::Place { .. } | NodeEdit::Remove(_)
                )
            })
        {
            self.structural_ops.insert((op.id.sequence, op.id));
        }
        self.heads
            .entry(op.id.writer)
            .and_modify(|head| *head = (*head).max(op.id))
            .or_insert(op.id);
        Ok(outcome)
    }

    #[cfg(any(feature = "collaboration", test))]
    pub(crate) fn apply_checked(
        &mut self,
        doc: &mut ProjectedDocument<OperationId>,
        op: &DocumentOperation,
        accepts: impl FnOnce(&Document, &Document) -> bool,
    ) -> Result<ApplyOutcome, EditorError> {
        let before = self.operations().len();
        let mut candidate = doc.clone();
        let ids = self.ids.clone();
        let outcome = self.apply(&mut candidate, op)?;
        if outcome == ApplyOutcome::Applied {
            if !accepts(doc, &candidate) {
                self.ids = ids;
                self.restore_prefix(before);
                return Err(EditorError::InvalidStructure);
            }
            *doc = candidate;
        }
        Ok(outcome)
    }

    pub(crate) fn apply(
        &mut self,
        doc: &mut ProjectedDocument<OperationId>,
        op: &DocumentOperation,
    ) -> Result<ApplyOutcome, EditorError> {
        let fresh = doc.unissued_node_ids();
        self.apply_with_ids(doc, op, fresh)
    }

    fn apply_with_ids(
        &mut self,
        doc: &mut ProjectedDocument<OperationId>,
        op: &DocumentOperation,
        fresh: impl Iterator<Item = NodeId>,
    ) -> Result<ApplyOutcome, EditorError> {
        let before = self.operations().len();
        let outcome = self.apply_to_replica_state(op)?;
        if outcome == ApplyOutcome::Applied {
            if let Err(error) = self.update_document_from_replica(doc, op, fresh) {
                self.restore_prefix(before);
                return Err(error.into());
            }
            #[cfg(test)]
            self.document_updates.push(op.id);
        }
        Ok(outcome)
    }

    // A failed projection must not leave the attempted operation in the log.
    // Replaying the accepted prefix keeps the normal path free of log copies.
    pub(crate) fn restore_prefix(&mut self, len: usize) {
        #[cfg(test)]
        self.document_updates
            .retain(|id| self.log.records()[..len].iter().any(|op| op.id == *id));
        let log = std::mem::take(&mut self.log);
        self.heads.clear();
        self.structural_ops.clear();
        self.texts.clear();
        self.known_nodes.clear();
        self.relocations = Relocations::default();
        self.undone = UndoState::default();
        for op in &log.records()[..len] {
            self.apply_to_replica_state(op)
                .expect("previously accepted operation");
        }
    }

    fn update_document_from_replica(
        &mut self,
        doc: &mut ProjectedDocument<OperationId>,
        op: &DocumentOperation,
        fresh: impl Iterator<Item = NodeId>,
    ) -> Result<(), EditError> {
        if let Some(edit) = self.text_replacement_for_patch(doc, op) {
            doc.apply(Transaction::new([edit]), |_| None)?;
        } else {
            let (edits, ids) = self.edits_to_match_replica(doc, fresh)?;
            if !edits.is_empty() {
                doc.apply(Transaction::new(edits), |id| ids.shared.get(&id).copied())?;
            }
            self.ids = ids;
        }
        Ok(())
    }

    fn text_replacement_for_patch(&self, doc: &Document, op: &DocumentOperation) -> Option<Edit> {
        if let DocumentEdit::Patch(edits) = &op.edit
            && let [NodeEdit::Text { node, .. }] = edits.as_slice()
            && let Some(local) = self.ids.local_id(*node)
            && let Some(kind) = doc.node(local).map(|n| n.kind())
            && matches!(kind, NodeKind::CodeBlock(kind::CodeBlock{ code: body, .. }) | NodeKind::Text(kind::Text(body)) | NodeKind::Code(kind::Code(body)) if !body.is_empty())
        {
            let text = self.texts[node].text();
            if !text.is_empty() {
                return Some(Edit::ReplaceNodeText { node: local, text });
            }
        }
        None
    }

    fn visit_visible_nodes_from_history(
        &self,
        mut visit: impl FnMut(OperationId, Option<OperationId>, NodeKind) -> Result<(), DocumentError>,
    ) -> Result<(), DocumentError> {
        let mut kinds = BTreeMap::from([
            (ROOT_PARAGRAPH, NodeKind::from(kind::Paragraph)),
            (FIRST_TEXT, NodeKind::from(kind::Text(String::new()))),
        ]);
        let mut children = BTreeMap::from([
            (None, vec![ROOT_PARAGRAPH]),
            (Some(ROOT_PARAGRAPH), vec![FIRST_TEXT]),
        ]);
        let mut parents =
            BTreeMap::from([(ROOT_PARAGRAPH, None), (FIRST_TEXT, Some(ROOT_PARAGRAPH))]);
        let mut removed = HashSet::from([FIRST_TEXT]);
        for (_, id) in &self.structural_ops {
            let op = self.log.get(id).expect("committed structural operation");
            let DocumentEdit::Patch(edits) = &op.edit else {
                continue;
            };
            let active = !self.undone.is_undone(&op.id);
            for edit in edits {
                match edit {
                    NodeEdit::Kind { node, kind } => {
                        if active {
                            kinds.insert(*node, kind.clone());
                            removed.remove(node);
                        } else if !kinds.contains_key(node) {
                            kinds.insert(*node, kind.clone());
                            removed.insert(*node);
                        }
                    }
                    NodeEdit::Place {
                        node,
                        parent,
                        after,
                    } => {
                        if !active && parents.contains_key(node) {
                            continue;
                        }
                        // Concurrent reparenting may make the proposed parent
                        // a descendant. Keep the preceding acyclic placement.
                        let ancestors =
                            std::iter::successors(*parent, |id| parents.get(id).copied().flatten());
                        if ancestors.into_iter().any(|ancestor| ancestor == *node) {
                            continue;
                        }
                        if let Some(previous) = parents.insert(*node, *parent) {
                            children
                                .entry(previous)
                                .or_default()
                                .retain(|id| id != node);
                        }
                        let list = children.entry(*parent).or_default();
                        let index = after
                            .and_then(|id| list.iter().position(|n| *n == id))
                            .map_or(0, |i| i + 1);
                        list.insert(index, *node);
                    }
                    NodeEdit::Remove(key) => {
                        if active {
                            removed.insert(*key);
                        }
                    }
                    NodeEdit::Text { .. } | NodeEdit::Relocate { .. } => {}
                }
            }
        }
        let mut has_text_block = false;
        let mut visible = Vec::new();
        let mut stack: Vec<_> = children[&None].iter().rev().map(|id| (*id, None)).collect();
        while let Some((id, parent)) = stack.pop() {
            let Some(kind) = kinds.get(&id) else {
                continue;
            };
            // Concurrent moves can propose an incompatible parent or a nested link.
            let ancestors = std::iter::successors(parent, |p| parents[p]).map(|p| &kinds[&p]);
            if !kind.can_be_placed_under(ancestors) {
                continue;
            }
            let kind = kinds.get_mut(&id).unwrap();
            if let Some(body) = node_text_mut(kind)
                && let Some(text) = self.texts.get(&id)
            {
                *body = text.text();
            }
            if removed.contains(&id)
                && !matches!(kind, NodeKind::Text(kind::Text(t)) | NodeKind::Code(kind::Code(t)) if !t.is_empty())
            {
                continue;
            }
            has_text_block |= kind.is_text_block();
            visible.push((id, parent));
            if let Some(list) = children.get(&Some(id)) {
                stack.extend(list.iter().rev().map(|child| (*child, Some(id))));
            }
        }
        if !has_text_block {
            // Rematerialize the reserved paragraph once, even if a peer had
            // given it another kind. Its old children belong to that layout.
            let mut replaced = HashSet::from([CARET_PARAGRAPH]);
            visible.retain(|&(id, parent)| {
                if parent.is_some_and(|p| replaced.contains(&p)) {
                    replaced.insert(id);
                }
                !replaced.contains(&id)
            });
            kinds.insert(CARET_PARAGRAPH, NodeKind::from(kind::Paragraph));
            visible.push((CARET_PARAGRAPH, None));
        }
        for (id, parent) in visible {
            visit(
                id,
                parent,
                kinds.remove(&id).expect("visible node has a kind"),
            )?;
        }
        Ok(())
    }

    /// The ID mapping becomes valid once the caller applies the returned edits.
    fn edits_to_match_replica(
        &self,
        doc: &ProjectedDocument<OperationId>,
        mut unissued_ids: impl Iterator<Item = NodeId>,
    ) -> Result<(Vec<Edit>, NodeMap), DocumentError> {
        let old_sibling_indices: HashMap<_, _> = std::iter::once(doc.blocks())
            .chain(doc.walk().map(|node| node.children()))
            .flat_map(|children| children.iter().enumerate().map(|(i, &id)| (id, i)))
            .collect();
        let mut ids = NodeMap::default();
        let mut retained_nodes = HashSet::new();
        let mut sibling_indices = HashMap::new();
        let mut insertions = Vec::new();
        self.visit_visible_nodes_from_history(|key, parent, kind| {
            let parent = parent.map(|p| ids.local_id(p).expect("parent precedes its children"));
            let id = doc
                .assigned(&key)
                .or_else(|| unissued_ids.next())
                .ok_or(DocumentError::NodeIdExhausted)?;
            ids.insert(id, key);
            let (new_index, min_old_index) = sibling_indices.entry(parent).or_insert((0, 0));
            // Keep siblings already in the required relative order. A moved
            // subtree is removed once and reinserted with its original IDs.
            if parent.is_none_or(|p| retained_nodes.contains(&p))
                && let Some(node) = doc.node(id)
                && node.parent() == parent
                && node.kind() == &kind
                && old_sibling_indices[&id] >= *min_old_index
            {
                retained_nodes.insert(id);
                *min_old_index = old_sibling_indices[&id] + 1;
            } else {
                insertions.push(Edit::InsertNode {
                    id,
                    parent,
                    index: *new_index,
                    kind,
                });
            }
            *new_index += 1;
            Ok(())
        })?;
        let mut edits: Vec<_> = doc
            .walk()
            .filter(|n| {
                !retained_nodes.contains(&n.id())
                    && n.parent().is_none_or(|p| retained_nodes.contains(&p))
            })
            .map(|n| Edit::RemoveNode(n.id()))
            .collect();
        edits.extend(insertions);
        Ok((edits, ids))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use stratalith_document::builder::{document, paragraph};

    #[test]
    fn removing_the_first_paragraph_emits_only_its_removal() {
        let doc = document([paragraph([])]).unwrap();
        let first = doc.blocks()[0];
        let mut replica = Replica::default();
        replica.ids.insert(first, ROOT_PARAGRAPH);
        let mut doc = replica.ids.project(doc);
        let create_id = OperationId {
            writer: [1; 16],
            sequence: 1,
            operation: 0,
        };
        let second = OperationId {
            operation: 1,
            ..create_id
        };
        let create = replica.operation_with_current_dependencies(
            create_id,
            DocumentEdit::Patch(vec![
                NodeEdit::Kind {
                    node: second,
                    kind: kind::Paragraph.into(),
                },
                NodeEdit::Place {
                    node: second,
                    parent: None,
                    after: Some(ROOT_PARAGRAPH),
                },
            ]),
        );
        replica.apply(&mut doc, &create).unwrap();
        let remaining = doc.blocks()[1];
        let remove = replica.operation_with_current_dependencies(
            OperationId {
                sequence: 2,
                ..create_id
            },
            DocumentEdit::Patch(vec![NodeEdit::Remove(ROOT_PARAGRAPH)]),
        );
        replica.apply_to_replica_state(&remove).unwrap();
        let (edits, node_ids_after_edits) = replica
            .edits_to_match_replica(&doc, doc.unissued_node_ids())
            .unwrap();

        assert!(matches!(edits.as_slice(), [Edit::RemoveNode(id)] if *id == first));
        assert_eq!(node_ids_after_edits.local_id(second), Some(remaining));
    }

    #[test]
    fn failed_projection_keeps_the_prefix_and_accepts_the_same_operation_on_retry() {
        let doc = document([paragraph([])]).unwrap();
        let root = doc.blocks()[0];
        let mut replica = Replica::default();
        replica.ids.insert(root, ROOT_PARAGRAPH);
        let mut doc = replica.ids.project(doc);
        let id = OperationId {
            writer: [1; 16],
            sequence: 1,
            operation: 0,
        };
        let seed = replica.operation_with_current_dependencies(
            id,
            DocumentEdit::Patch(vec![NodeEdit::Kind {
                node: ROOT_PARAGRAPH,
                kind: kind::Paragraph.into(),
            }]),
        );
        replica.apply(&mut doc, &seed).unwrap();
        let remove = replica.operation_with_current_dependencies(
            OperationId { sequence: 2, ..id },
            DocumentEdit::Patch(vec![NodeEdit::Remove(ROOT_PARAGRAPH)]),
        );
        let next = doc.unissued_node_ids().next();
        // Removing the last paragraph needs an ID for the replacement caret.
        let result = replica.apply_with_ids(&mut doc, &remove, std::iter::empty());
        assert!(matches!(
            result,
            Err(EditorError::Edit(EditError::Document(
                DocumentError::NodeIdExhausted
            )))
        ));
        assert_eq!(replica.operations(), &[seed]);
        assert_eq!(replica.ids.local_id(ROOT_PARAGRAPH), Some(root));
        assert_eq!(doc.blocks(), &[root]);
        assert_eq!(doc.assigned(&CARET_PARAGRAPH), None);
        assert_eq!(doc.unissued_node_ids().next(), next);
        assert_eq!(
            replica.apply(&mut doc, &remove).unwrap(),
            ApplyOutcome::Applied
        );
        assert_eq!(doc.assigned(&CARET_PARAGRAPH), next);
        assert_eq!(
            replica.apply(&mut doc, &remove).unwrap(),
            ApplyOutcome::Duplicate
        );
    }

    #[test]
    fn projecting_a_conflict_restores_the_reserved_caret_id_only_once() {
        let doc = document([paragraph([])]).unwrap();
        let mut replica = Replica::default();
        replica.ids.insert(doc.blocks()[0], ROOT_PARAGRAPH);
        let mut doc = replica.ids.project(doc);
        let id = OperationId {
            writer: [1; 16],
            sequence: 1,
            operation: 0,
        };
        let remove = replica.operation_with_current_dependencies(
            id,
            DocumentEdit::Patch(vec![NodeEdit::Remove(ROOT_PARAGRAPH)]),
        );
        replica.apply(&mut doc, &remove).unwrap();
        let caret = doc.blocks()[0];
        let conflict = replica.operation_with_current_dependencies(
            OperationId { sequence: 2, ..id },
            DocumentEdit::Patch(vec![
                NodeEdit::Kind {
                    node: CARET_PARAGRAPH,
                    kind: kind::ThematicBreak.into(),
                },
                NodeEdit::Place {
                    node: CARET_PARAGRAPH,
                    parent: None,
                    after: None,
                },
            ]),
        );

        replica.apply(&mut doc, &conflict).unwrap();

        assert_eq!(doc.blocks(), &[caret]);
        assert!(doc.node(caret).unwrap().is_kind(kind::Paragraph));
        assert_eq!(replica.ids.local_id(CARET_PARAGRAPH), Some(caret));
    }
}
