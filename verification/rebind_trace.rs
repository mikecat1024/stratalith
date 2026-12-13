use crate::{
    Document, DocumentError, Edit, EditError, NodeId, NodeMap, OperationId, ProjectedDocument,
    operation_order, projection_trace::{inputs, permanent, reserve, run, trace},
    rebind::bind_visible, remap::Change, reservations::{mapping, stable}, reserved_ids::valid,
    seed_ids::distinct, structural_width::fits, wrap::sound,
};
use vstd::{prelude::*, std_specs::iter::IteratorSpec};

verus! {
type Projection = ProjectedDocument<OperationId>;
type State = (Document, Map<OperationId, NodeId>);
type Trace = (Seq<State>, Seq<Result<Seq<Change>, EditError>>);

spec fn restored(view: Projection, keys: Seq<OperationId>, ids: NodeMap) -> bool {
    &&& ids.valid()
    &&& forall|k: OperationId| #[trigger] ids.back(k) ==
        if keys.contains(k) { view.lookup(k) } else { None }
}

// Even with no new IDs left, every historical key must be able to
// reappear. Check all prefixes, including duplicates and unknown keys.
fn revisit(view: &Projection, keys: &[OperationId]) -> (ids: NodeMap)
    requires view.can_lookup(), valid(view.document.arena.next_id, view.known@),
    ensures restored(*view, keys@, ids),
{
    let mut ids = NodeMap::default();
    let mut empty = Vec::<NodeId>::new().into_iter();
    let mut i = 0;
    while i < keys.len()
        invariant
            i <= keys.len(), view.can_lookup(), valid(view.document.arena.next_id, view.known@),
            empty.obeys_prophetic_iter_laws(), empty.remaining().len() == 0,
            restored(*view, keys@.take(i as int), ids),
        decreases keys.len() - i,
    {
        let k = keys[i];
        let ghost before = ids;
        let ghost seen = keys@.take(i as int);
        proof {
            if let Some(id) = view.lookup(k) {
                ids.inverse(id, k);
                if let Some(other) = ids.key(id) {
                    ids.inverse(id, other);
                    assert(view.lookup(other) == Some(id));
                    assert(view.known@[other] == view.known@[k]);
                    assert(k == other);
                }
                assert(ids.can_bind(id, k));
            }
        }
        let result = bind_visible(view, &mut ids, k, &mut empty);
        proof {
            assert(result == match view.lookup(k) {
                Some(id) => Ok(id),
                None => Err(DocumentError::NodeIdExhausted),
            });
            assert(keys@.take(i+1) =~= seen.push(k));
            assert forall|q: OperationId| #[trigger] ids.back(q) ==
                if keys@.take(i+1).contains(q) { view.lookup(q) } else { None } by {
                if seen.push(k).contains(q) {
                    let j = seen.push(k).index_of(q);
                    if j < seen.len() { assert(seen[j] == q); }
                } else if seen.contains(q) {
                    assert(seen.push(k)[seen.index_of(q)] == q);
                } else if q == k {
                    assert(seen.push(k)[seen.len() as int] == q);
                }
                if q != k { assert(ids.back(q) == before.back(q)); }
            }
        }
        i += 1;
    }
    assert(keys@.take(i as int) =~= keys@);
    ids
}

// Start at the public constructor. A key first assigned at any intermediate
// revision still identifies the same node after all later batches.
fn replay<F: Fn(NodeId) -> Option<OperationId>>(
    doc: Document, seed: impl Fn(NodeId) -> Option<OperationId>,
    requests: Vec<(Vec<Edit>, F)>, keys: &[OperationId],
) -> (r: (Projection, NodeMap, Ghost<Trace>))
    requires
        sound(doc), stable(seed), distinct(doc, mapping(seed)),
        inputs(requests@), fits(doc, reserve(requests@, 0)),
    ensures ({
        let t = r.2@;
        &&& trace(t.0[0], requests@, t) && t.1.len() == requests@.len()
        &&& t.0[0].0 == doc && t.0.last() == (r.0.document, r.0.known@)
        &&& restored(r.0, keys@, r.1)
        &&& forall|i: int, k: OperationId| 0 <= i < t.0.len() && keys@.contains(k)
            && #[trigger] t.0[i].1.contains_key(k) ==> {
                &&& r.1.back(k) == Some(t.0[i].1[k])
                &&& r.1.key(t.0[i].1[k]) == Some(k)
            }
    }),
{
    let (view, history) = run(doc, seed, requests);
    proof { operation_order::order_laws(); }
    let ids = revisit(&view, keys);
    proof {
        let t = history@;
        assert forall|i: int, k: OperationId| 0 <= i < t.0.len() && keys@.contains(k)
            && #[trigger] t.0[i].1.contains_key(k) implies {
                &&& ids.back(k) == Some(t.0[i].1[k])
                &&& ids.key(t.0[i].1[k]) == Some(k)
            } by {
            permanent(t.0[0], requests@, t, i, t.0.len()-1, k);
            ids.inverse(t.0[i].1[k], k);
        }
    }
    (view, ids, history)
}
}
