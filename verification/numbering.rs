use crate::{
    DocumentError, NodeId, NodeMap, OperationId, ProjectedDocument, rebind::bind_visible,
    reserved_ids::valid, unissued::supply,
};
use vstd::{prelude::*, std_specs::iter::IteratorSpec};

verus! {
type Projection = ProjectedDocument<OperationId>;

// The rank of a new node counts only first-time assignments in the
// preceding prefix. Historical keys cost nothing, even when hidden.
pub(crate) open spec fn cursor(view: Projection, keys: Seq<OperationId>, n: int) -> nat
    decreases n,
{
    if n <= 0 { view.document.arena.next_id as nat }
    else {
        cursor(view, keys, n-1) + if view.known@.contains_key(keys[n-1]) { 0nat } else { 1nat }
    }
}

pub(crate) open spec fn number(view: Projection, keys: Seq<OperationId>, i: int) -> NodeId {
    if view.known@.contains_key(keys[i]) { view.known@[keys[i]] }
    else { NodeId(cursor(view, keys, i) as u64) }
}

pub(crate) open spec fn prefix(view: Projection, keys: Seq<OperationId>, n: int, ids: NodeMap) -> bool {
    let start = view.document.arena.next_id;
    let next = cursor(view, keys, n);
    &&& ids.valid() && 0 <= n <= keys.len() && start <= next <= u64::MAX
    &&& forall|i: int| 0 <= i < n ==> {
        let k = #[trigger] keys[i];
        let id = number(view, keys, i);
        &&& ids.key(id) == Some(k) && ids.back(k) == Some(id)
        &&& id.0 < next
        &&& !view.known@.contains_key(k) ==> start <= id.0
    }
    &&& forall|k: OperationId| #[trigger] ids.back(k).is_some() ==>
        exists|i: int| 0 <= i < n && #[trigger] keys[i] == k
}

proof fn available(view: Projection, keys: Seq<OperationId>, n: int, ids: NodeMap)
    requires prefix(view, keys, n, ids), n < keys.len(), keys.no_duplicates(),
        valid(view.document.arena.next_id, view.known@),
        view.lookup(keys[n]).is_some() || cursor(view, keys, n) < u64::MAX,
    ensures ids.can_bind(number(view, keys, n), keys[n]),
{
    let k = keys[n];
    let id = number(view, keys, n);
    if ids.back(k).is_some() {
        let i = choose|i: int| 0 <= i < n && #[trigger] keys[i] == k;
        assert(keys[i] != keys[n]);
    }
    if let Some(other) = ids.key(id) {
        ids.inverse(id, other);
        assert(ids.back(other) == Some(id));
        assert(ids.back(other).is_some());
        let i = choose|i: int| 0 <= i < n && #[trigger] keys[i] == other;
        assert(ids.back(keys[i]) == Some(number(view, keys, i)));
        assert(number(view, keys, i) == id);
        assert(id.0 < cursor(view, keys, n));
        assert(view.known@.contains_key(k));
        assert(view.known@.contains_key(other));
        assert(view.known@[other] == view.known@[k]);
        assert(other == k);
    }
}

proof fn extend(view: Projection, keys: Seq<OperationId>, n: int, ids: NodeMap, after: NodeMap)
    requires prefix(view, keys, n, ids), n < keys.len(), keys.no_duplicates(),
        valid(view.document.arena.next_id, view.known@), after.valid(),
        view.lookup(keys[n]).is_some() || cursor(view, keys, n) < u64::MAX,
        ids.bound(after, number(view, keys, n), keys[n]),
    ensures prefix(view, keys, n+1, after),
{
    let id = number(view, keys, n);
    assert(id.0 < cursor(view, keys, n+1));
    assert forall|i: int| 0 <= i < n+1 implies {
        let k = #[trigger] keys[i];
        let item = number(view, keys, i);
        &&& after.key(item) == Some(k) && after.back(k) == Some(item)
        &&& item.0 < cursor(view, keys, n+1)
        &&& !view.known@.contains_key(k) ==> view.document.arena.next_id <= item.0
    } by {
        if i < n { assert(keys[i] != keys[n]); }
        after.inverse(number(view, keys, i), keys[i]);
    }
    assert forall|k: OperationId| #[trigger] after.back(k).is_some() implies
        (exists|i: int| 0 <= i < n+1 && #[trigger] keys[i] == k) by {
        if k != keys[n] {
            assert(ids.back(k).is_some());
            let i = choose|i: int| 0 <= i < n && #[trigger] keys[i] == k;
        }
    }
}

proof fn tail<I: Iterator<Item = NodeId>>(a: I, b: I, next: u64)
    requires supply(a, next), next < u64::MAX, b.obeys_prophetic_iter_laws(),
        b.remaining() == a.remaining().skip(1), b.produces() == a.produces().skip(1),
    ensures supply(b, (next+1) as u64),
{
    assert forall|i: int| 0 <= i < b.remaining().len() && #[trigger] b.produces()[i]
        implies b.remaining()[i].0 == next + 1 + i by {
        assert(a.produces()[i+1]);
        assert(b.remaining()[i] == a.remaining()[i+1]);
    }
}

// Consume a traversal once, with the actual projection and allocator.
// An error identifies the first key that would need an unavailable ID.
pub(crate) fn assign(view: &Projection, keys: &[OperationId])
    -> (r: (NodeMap, Result<(), (usize, DocumentError)>))
    requires view.can_lookup(), valid(view.document.arena.next_id, view.known@),
        keys@.no_duplicates(),
    ensures match r.1 {
        Ok(()) => prefix(*view, keys@, keys@.len() as int, r.0),
        Err((i, e)) => {
            &&& prefix(*view, keys@, i as int, r.0)
            &&& i < keys.len() && e == DocumentError::NodeIdExhausted
            &&& cursor(*view, keys@, i as int) == u64::MAX
            &&& view.lookup(keys@[i as int]).is_none()
        },
    },
{
    let mut ids = NodeMap::default();
    let mut fresh = view.unissued_node_ids();
    let mut i = 0;
    while i < keys.len()
        invariant
            i <= keys.len(), view.can_lookup(), valid(view.document.arena.next_id, view.known@),
            keys@.no_duplicates(), prefix(*view, keys@, i as int, ids),
            supply(fresh, cursor(*view, keys@, i as int) as u64),
        decreases keys.len() - i,
    {
        let k = keys[i];
        let ghost a = fresh;
        let ghost before = ids;
        let ghost next = cursor(*view, keys@, i as int);
        let result = bind_visible(view, &mut ids, k, &mut fresh);
        proof {
            if view.lookup(k).is_some() || next < u64::MAX {
                available(*view, keys@, i as int, before);
                if view.lookup(k).is_none() {
                    assert(a.produces()[0]);
                    assert(a.remaining()[0].0 == next);
                    tail(a, fresh, next as u64);
                }
                assert(result == Ok(number(*view, keys@, i as int)));
                extend(*view, keys@, i as int, before, ids);
            }
        }
        if let Err(error) = result { return (ids, Err((i, error))); }
        i += 1;
    }
    (ids, Ok(()))
}
}
