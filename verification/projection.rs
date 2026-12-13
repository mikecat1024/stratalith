use crate::{
    Document, DocumentError, Edit, EditError, NodeId, OperationId,
    dispatch::{ChangeSet, Transaction}, operation_order,
    projected::{ProjectedDocument, binding_error},
    reservations::{BindingError, mapping, plan, stable},
    reserved_ids::{establish, valid}, retirement::inserts,
    seed_ids::{bindings, distinct}, wrap::sound,
};
use vstd::{prelude::*, std_specs::btree::btree_map_wf};

verus! {
type Projection = ProjectedDocument<OperationId>;
type Reply = Result<ChangeSet, EditError>;

// An earlier edit in the batch can already have failed. For a single
// unauthorized insertion the unavailable ID is necessarily the one supplied.
pub(crate) open spec fn rejected(
    view: Projection, xs: Seq<Edit>, keys: spec_fn(NodeId) -> Option<OperationId>,
    id: NodeId, result: Reply,
) -> bool {
    &&& result.is_err()
    &&& match plan(view.document.arena.next_id, view.known@, keys, xs, xs.len() as int) {
        Err(e) => result == Err(binding_error(e)),
        Ok(_) => false,
    }
    &&& xs.len() == 1 ==> result == Err(EditError::Document(DocumentError::NodeUnavailable(id)))
}

// The caller supplies an earlier number, but the proposed key has no
// assignment to that number. The batch may contain other edits on either side.
pub(crate) fn reject(
    view: &mut Projection, edits: Vec<Edit>, key: impl Fn(NodeId) -> Option<OperationId>,
    Ghost(id): Ghost<NodeId>,
) -> (r: Reply)
    requires
        stable(key), btree_map_wf(&old(view).known),
        valid(old(view).document.arena.next_id, old(view).known@),
        inserts(edits@, id), id.0 < old(view).document.arena.next_id,
        match mapping(key)(id) {
            Some(k) => !old(view).known@.contains_key(k) || old(view).known@[k] != id,
            None => true,
        },
    ensures *final(view) == *old(view), rejected(*old(view), edits@, mapping(key), id, r),
{
    proof {
        operation_order::order_laws();
        let next = view.document.arena.next_id;
        let known = view.known@;
        let keys = mapping(key);
        let n = edits@.len() as int;
        let i = choose|i: int| 0 <= i < edits@.len() &&
            (#[trigger] edits@[i] matches Edit::InsertNode { id: supplied, .. } && supplied == id);
        if let Ok(fresh) = plan(next, known, keys, edits@, n) {
            establish(next, known, keys, edits@, n, fresh);
            let all = known.union_prefer_right(fresh);
            assert(keys(id).is_some());
            let k = keys(id).unwrap();
            assert(all.contains_key(k) && all[k] == id);
            if fresh.contains_key(k) { assert(fresh[k].0 >= next); }
            assert(false);
        }
        if n == 1 {
            assert(i == 0);
            reveal_with_fuel(plan, 2);
            assert(plan(next, known, keys, edits@, 1)
                == Err(BindingError::Unavailable(DocumentError::NodeUnavailable(id))));
        }
    }
    let tx = Transaction::new(edits);
    assert(tx.input() == edits@);
    view.apply(tx, key)
}

// A new projection over a cloned tree can only bind its live nodes. Even a
// caller who knows a deleted node's original shared key cannot restore it.
pub(crate) fn reopen(
    doc: Document, edits: Vec<Edit>, seed: impl Fn(NodeId) -> Option<OperationId>,
    key: impl Fn(NodeId) -> Option<OperationId>, query: OperationId, Ghost(id): Ghost<NodeId>,
) -> (r: (Projection, Option<NodeId>, Option<NodeId>, Reply))
    requires
        sound(doc), stable(seed), distinct(doc, mapping(seed)),
        stable(key), mapping(key)(id) == Some(query),
        id.0 < doc.arena.next_id, !doc.arena.nodes@.contains_key(id.0), inserts(edits@, id),
    ensures
        r.0.document == doc, bindings(doc, mapping(seed), r.0.known@),
        btree_map_wf(&r.0.known), valid(doc.arena.next_id, r.0.known@),
        r.1 == r.2, r.1 != Some(id), r.2 == r.0.lookup(query),
        rejected(r.0, edits@, mapping(key), id, r.3),
{
    proof { operation_order::order_laws(); }
    let mut view = ProjectedDocument::<OperationId>::new(doc, seed).unwrap();
    let before = view.assigned(&query);
    assert(before != Some(id));
    let ghost initial = view;
    let result = reject(&mut view, edits, key, Ghost(id));
    assert(view == initial);
    let after = view.assigned(&query);
    assert(before == after);
    (view, before, after, result)
}
}
