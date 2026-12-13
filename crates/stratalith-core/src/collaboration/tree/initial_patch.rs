use super::{
    Document, DocumentEdit, DocumentOperation, FIRST_TEXT, NodeEdit, NodeKind, NodeMap, OperationId,
    OperationLog, PositionError, ROOT_PARAGRAPH, TextBlockPosition, TextReplica, heads, kind,
    selective::Effects,
};
#[cfg(verus_keep_ghost)]
use crate::{
    NodeId, construction::paragraph, document_patch, first_preview::empty, first_steps::bindings,
    remap::Change, wrap::sound,
};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
use std::collections::HashSet;

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
pub(super) struct Source<'a> {
    pub(super) log: &'a OperationLog<OperationId, DocumentOperation>,
    pub(super) known: &'a HashSet<OperationId>,
    pub(super) effects: &'a Effects,
    pub(super) heads: &'a heads::Heads,
}

// On a fresh replica the first text leaf has the same shared identity on every
// peer. Other document shapes still need the general tree diff.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        empty(*old), sound(*old), old_ids.valid(), old_ids.key(NodeId(0)) == Some(ROOT_PARAGRAPH),
        forall|local: NodeId| #[trigger] old_ids.key(local).is_some()
            ==> old.arena.nodes@.contains_key(local.0),
        heads::valid(source.heads), source.heads@ == Map::empty(),
        crate::first_publish::empty(source.log, source.effects), source.known@ == Set::empty(),
        suffix matches Some((from, to)) ==> from.block == NodeId(0) && to.block == NodeId(0),
        exists|text: Seq<char>, log: Seq<Change>| #[trigger] paragraph(*new, text, log)
            && 0 < text.len() <= u32::MAX as int + 1,
    ensures
        r matches Ok(Some((op, ids))) && {
            &&& op.id == id && op.dependencies@ == seq![]
            &&& ids.valid() && bindings(ids, true) && ids.covers(*new)
            &&& forall|local: NodeId| #[trigger] ids.key(local).is_some()
                ==> new.arena.nodes@.contains_key(local.0)
            &&& forall|text: Seq<char>, log: Seq<Change>| #[trigger] paragraph(*new, text, log)
                ==> document_patch::initial(op, text)
        },
))]
pub(crate) fn prepare(
    old: &Document,
    old_ids: &NodeMap,
    new: &Document,
    source: Source<'_>,
    suffix: Option<(TextBlockPosition, TextBlockPosition)>,
    id: OperationId,
) -> Result<Option<(DocumentOperation, NodeMap)>, PositionError> {
    if !source.log.records().is_empty() || !source.known.is_empty() || !source.effects.texts.is_empty() {
        return Ok(None);
    }
    let [root] = old.blocks() else { return Ok(None) };
    let [next] = new.blocks() else { return Ok(None) };
    if root != next {
        return Ok(None);
    }
    // An empty paragraph has no text to relocate. Let CopiedSuffix::between
    // validate references to any other blocks and report the original error.
    if matches!(suffix, Some((from, to)) if from.block != *root || to.block != *next) {
        return Ok(None);
    }
    let Some(key) = old_ids.shared_id(*root) else { return Ok(None) };
    #[cfg(verus_keep_ghost)]
    proof! { crate::operation_order::pair(key, ROOT_PARAGRAPH); }
    if key != ROOT_PARAGRAPH {
        return Ok(None);
    }
    let Some(before) = old.node(*root) else { return Ok(None) };
    let Some(after) = new.node(*root) else { return Ok(None) };
    if !matches!(before.kind(), NodeKind::Paragraph(_))
        || !before.children().is_empty()
        || !matches!(after.kind(), NodeKind::Paragraph(_))
    {
        return Ok(None);
    }
    let [child] = after.children() else { return Ok(None) };
    let Some(leaf) = new.node(*child) else { return Ok(None) };
    let NodeKind::Text(kind::Text(body)) = leaf.kind() else { return Ok(None) };
    if body.is_empty() || leaf.parent() != Some(*root) || !leaf.children().is_empty() {
        return Ok(None);
    }

    if old_ids.shared_id(*child).is_some() {
        return Ok(None);
    }
    let mut ids = NodeMap::default();
    if !ids.bind(*root, ROOT_PARAGRAPH) || !ids.bind(*child, FIRST_TEXT) {
        return Err(PositionError::UnrepresentableDocument);
    }
    let edit = TextReplica::default()
        .prepare_replace(0..0, body.clone())
        .ok_or(PositionError::UnrepresentableDocument)?;
    let edits = vec![
        NodeEdit::Place { node: FIRST_TEXT, parent: Some(ROOT_PARAGRAPH), after: None },
        NodeEdit::Kind { node: FIRST_TEXT, kind: NodeKind::Text(kind::Text(String::new())) },
        NodeEdit::Text { node: FIRST_TEXT, edit },
    ];
    let op = heads::operation(source.heads, id, DocumentEdit::Patch(edits));
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(bindings(ids, true));
        assert forall|local: NodeId| #[trigger] new.arena.nodes@.contains_key(local.0)
            implies ids.key(local).is_some() by {
            assert(local == *root || local == *child);
        }
        assert forall|local: NodeId| #[trigger] ids.key(local).is_some()
            implies new.arena.nodes@.contains_key(local.0) by {
            assert(local == *root || local == *child);
        }
        assert(document_patch::initial(op, body@));
    }
    Ok(Some((op, ids)))
}
