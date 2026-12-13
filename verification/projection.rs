use crate::{Document, Edit, NodeId, OperationId, operation_order, project::assigned_id, remap::Change};
use crate::reservations::{BindingError, mapping, plan, stable};
use crate::reserved_ids::{establish, valid};
use crate::retirement::inserts;
use crate::seed_ids::distinct;
use crate::wrap::{EditHandler, sound};
use std::collections::BTreeMap;
use vstd::{prelude::*, std_specs::btree::btree_map_wf};

verus! {
// The caller supplies an earlier number, but the proposed key has no
// assignment to that number. The batch may contain other edits on either side.
pub(crate) fn reject<H: EditHandler>(
    doc: &mut Document, known: &mut BTreeMap<OperationId, NodeId>, edits: Vec<Edit>,
    key: impl Fn(NodeId) -> Option<OperationId>,
    error: impl FnOnce(BindingError) -> H::Error,
    Ghost(id): Ghost<NodeId>,
) -> (r: Result<Vec<Change>, H::Error>)
    requires
        stable(key), forall|e: BindingError| #[trigger] error.requires((e,)),
        btree_map_wf(old(known)), valid(old(doc).arena.next_id, old(known)@),
        inserts(edits@, id), id.0 < old(doc).arena.next_id,
        match mapping(key)(id) {
            Some(k) => !old(known)@.contains_key(k) || old(known)@[k] != id,
            None => true,
        },
    ensures r.is_err(), *final(doc) == *old(doc), *final(known) == *old(known),
{
    proof {
        operation_order::order_laws();
        let next = doc.arena.next_id;
        let keys = mapping(key);
        let n = edits@.len() as int;
        if let Ok(fresh) = plan(next, known@, keys, edits@, n) {
            establish(next, known@, keys, edits@, n, fresh);
            let i = choose|i: int| 0 <= i < edits@.len() &&
                (#[trigger] edits@[i] matches Edit::InsertNode { id: supplied, .. } && supplied == id);
            let all = known@.union_prefer_right(fresh);
            assert(keys(id).is_some());
            let k = keys(id).unwrap();
            assert(all.contains_key(k) && all[k] == id);
            if fresh.contains_key(k) { assert(fresh[k].0 >= next); }
            assert(false);
        }
    }
    doc.project_edits::<H, OperationId>(known, edits, key, error)
}

// A new projection over a cloned tree can only bind its live nodes. Even a
// caller who knows a deleted node's original shared key cannot restore it.
pub(crate) fn reopen<H: EditHandler>(
    doc: &mut Document, edits: Vec<Edit>, seed: impl Fn(NodeId) -> Option<OperationId>,
    key: impl Fn(NodeId) -> Option<OperationId>,
    error: impl FnOnce(BindingError) -> H::Error, query: OperationId, Ghost(id): Ghost<NodeId>,
) -> (r: Result<Vec<Change>, H::Error>)
    requires
        sound(*old(doc)), stable(seed), distinct(*old(doc), mapping(seed)),
        stable(key), mapping(key)(id) == Some(query),
        forall|e: BindingError| #[trigger] error.requires((e,)),
        id.0 < old(doc).arena.next_id, !old(doc).arena.nodes@.contains_key(id.0), inserts(edits@, id),
    ensures r.is_err(), *final(doc) == *old(doc),
{
    proof { operation_order::order_laws(); }
    let mut known = doc.seed_ids(seed).unwrap();
    let before = assigned_id(&known, &query);
    assert(before != Some(id));
    let result = reject::<H>(doc, &mut known, edits, key, error, Ghost(id));
    let after = assigned_id(&known, &query);
    assert(before == after);
    result
}
}
