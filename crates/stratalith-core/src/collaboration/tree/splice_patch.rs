use super::{DocumentEdit, DocumentOperation, NodeEdit, NodeId, NodeMap, OperationId, PositionError, TextReplica, TextSplice};
use std::collections::BTreeMap;
#[cfg(verus_keep_ghost)]
use super::TextEdit;
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, std_specs::btree::{
    btree_map_wf, lemma_btree_map_get_ensures_if_obeys_cmp_concrete_eq,
}};

#[cfg(verus_keep_ghost)]
verus! {
pub(crate) open spec fn ready(
    texts: &BTreeMap<OperationId, TextReplica>, node: Option<OperationId>,
) -> bool {
    &&& btree_map_wf(texts)
    &&& match node {
        Some(k) if texts@.contains_key(k) => texts@[k].ready(),
        _ => true,
    }
}

pub(crate) open spec fn prepared(
    replica: &TextReplica, node: OperationId, splice: TextSplice, id: OperationId,
    dependencies: Seq<OperationId>, op: DocumentOperation,
) -> bool {
    let range = splice.range;
    let ids = replica.visible_ids();
    &&& range.start <= range.end <= replica.rendered().len()
    &&& op.id == id && op.dependencies@ == dependencies
    &&& op.edit matches DocumentEdit::Patch(edits) && {
        &&& edits@.len() == 1
        &&& edits@[0] matches NodeEdit::Text {
            node: target, edit: TextEdit::Replace { insert_after, deletes, text },
        } && {
            &&& target == node && text@ == splice.insert@
            &&& insert_after == if range.start == 0 { None } else { Some(ids[range.start - 1]) }
            &&& crate::text_replica::spans_cover(
                deletes@, ids.subrange(range.start as int, range.end as int))
            &&& (deletes@.len() == 0) == (range.start == range.end)
        }
    }
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires ids.valid(), ready(texts, ids.key(local)),
    ensures
        r.is_ok() == (ids.key(local) matches Some(k) && texts@.contains_key(k)
            && splice.range.start <= splice.range.end <= texts@[k].rendered().len()),
        r.is_err() ==> r == Err(PositionError::UnrepresentableDocument),
        r matches Ok(op) ==> {
            let k = ids.key(local).unwrap();
            &&& ids.back(k) == Some(local)
            &&& prepared(&texts@[k], k, splice, id, dependencies@, op)
        },
))]
pub(super) fn prepare(
    texts: &BTreeMap<OperationId, TextReplica>,
    ids: &NodeMap,
    local: NodeId,
    splice: TextSplice,
    id: OperationId,
    dependencies: Vec<OperationId>,
) -> Result<DocumentOperation, PositionError> {
    let node = ids.required(local)?;
    let found = texts.get(&node);
    #[cfg(verus_keep_ghost)]
    proof! {
        crate::operation_order::order_laws();
        lemma_btree_map_get_ensures_if_obeys_cmp_concrete_eq(texts, &node, found);
    }
    let replica = found.ok_or(PositionError::UnrepresentableDocument)?;
    let edit = replica.prepare_replace(splice.range, splice.insert)
        .ok_or(PositionError::UnrepresentableDocument)?;
    Ok(DocumentOperation {
        id,
        dependencies,
        edit: DocumentEdit::Patch(vec![NodeEdit::Text { node, edit }]),
    })
}
