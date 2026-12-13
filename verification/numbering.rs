use crate::{
    DocumentError, NodeId, NodeMap, OperationId, ProjectedDocument,
    rebind::{bind_visible, expected, parent_id, parent_result},
    replay_layout::walk::{self, Site, ordered}, reserved_ids::valid, unissued::supply,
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

pub(crate) open spec fn mapped_parent(
    view: Projection, keys: Seq<OperationId>, xs: Seq<Site>, i: int, ids: NodeMap,
) -> bool {
    let parent = xs[i].1;
    match parent {
        None => parent_result(ids, parent) == Ok(None),
        Some(k) => {
            let j = keys.index_of(k);
            let id = number(view, keys, j);
            &&& keys.contains(k) && 0 <= j < i && xs[j].0 == k
            &&& ids.back(k) == Some(id) && ids.key(id) == Some(k)
            &&& parent_result(ids, parent) == Ok(Some(id))
        },
    }
}

// An accepted walk visits the parent before the child. Its number is
// available even before binding the child and stays fixed in later prefixes.
pub(crate) proof fn resolve_parent(
    view: Projection, keys: Seq<OperationId>, xs: Seq<Site>, i: int, n: int, ids: NodeMap,
)
    requires ordered(xs), walk::keys(xs) == keys, prefix(view, keys, n, ids),
        0 <= i <= n, i < xs.len(),
    ensures mapped_parent(view, keys, xs, i, ids), parent_result(ids, xs[i].1).is_ok(),
{
    if let Some(k) = xs[i].1 {
        let j = choose|j: int| 0 <= j < i && (#[trigger] xs[j]).0 == xs[i].1.unwrap();
        assert(keys[j] == k);
        assert(keys.contains(k));
        assert(keys[keys.index_of(k)] == k);
        assert(keys.index_of(k) == j);
        assert(ids.back(k) == Some(number(view, keys, j)));
    }
}

// Lift the result of a single visible binding to the traversal prefix.
pub(crate) proof fn bound<I: Iterator<Item = NodeId>>(
    view: Projection, before: NodeMap, ids: NodeMap, key: OperationId, initial: I, fresh: I,
    keys: Seq<OperationId>, i: int, result: Result<NodeId, DocumentError>,
)
    requires
        view.can_lookup(), valid(view.document.arena.next_id, view.known@),
        keys.no_duplicates(), 0 <= i < keys.len(), key == keys[i],
        prefix(view, keys, i, before), supply(initial, cursor(view, keys, i) as u64),
        result == expected(view, before, key, initial.remaining()),
        ids.valid(),
        result.is_err() ==> ids == before,
        result matches Ok(id) ==> before.bound(ids, id, key)
            && (view.lookup(key) == Some(id)
                || (view.lookup(key).is_none() && id.0 >= view.document.arena.next_id)),
        view.lookup(key).is_some() ==> fresh == initial,
        view.lookup(key).is_none() ==> {
            let xs = initial.remaining();
            let made = initial.produces();
            &&& fresh.obeys_prophetic_iter_laws()
            &&& made.len() == xs.len()
            &&& xs.len() > 0 ==> made[0]
            &&& fresh.produces() == if xs.len() > 0 { made.skip(1) } else { made }
            &&& fresh.remaining() == if xs.len() > 0 { xs.skip(1) } else { seq![] }
        },
    ensures match result {
        Ok(id) => {
            &&& id == number(view, keys, i)
            &&& prefix(view, keys, i+1, ids)
            &&& supply(fresh, cursor(view, keys, i+1) as u64)
        },
        Err(e) => {
            &&& e == DocumentError::NodeIdExhausted && ids == before
            &&& cursor(view, keys, i) == u64::MAX
            &&& view.lookup(key).is_none()
        },
    },
{
    let next = cursor(view, keys, i);
    if view.lookup(key).is_some() || next < u64::MAX {
        available(view, keys, i, before);
        if view.lookup(key).is_none() {
            assert(initial.produces()[0]);
            assert(initial.remaining()[0].0 == next);
            tail(initial, fresh, next as u64);
        }
        assert(result == Ok(number(view, keys, i)));
        extend(view, keys, i, before, ids);
    }
}

pub(crate) fn bind<I: Iterator<Item = NodeId>>(
    view: &Projection, ids: &mut NodeMap, key: OperationId, fresh: &mut I,
    Ghost(keys): Ghost<Seq<OperationId>>, i: usize,
) -> (r: Result<NodeId, DocumentError>)
    requires
        view.can_lookup(), valid(view.document.arena.next_id, view.known@),
        keys.no_duplicates(), i < keys.len(), key == keys[i as int],
        prefix(*view, keys, i as int, *old(ids)),
        supply(*old(fresh), cursor(*view, keys, i as int) as u64),
    ensures match r {
        Ok(id) => {
            &&& id == number(*view, keys, i as int)
            &&& prefix(*view, keys, i+1, *final(ids))
            &&& supply(*final(fresh), cursor(*view, keys, i+1) as u64)
        },
        Err(e) => {
            &&& e == DocumentError::NodeIdExhausted && *final(ids) == *old(ids)
            &&& cursor(*view, keys, i as int) == u64::MAX
            &&& view.lookup(key).is_none()
        },
    },
{
    let result = bind_visible(view, ids, key, fresh);
    proof {
        bound(*view, *old(ids), *ids, key, *old(fresh), *fresh, keys, i as int, result);
    }
    result
}

// Consume a traversal once, with the actual projection and allocator.
// An error identifies the first key that would need an unavailable ID.
pub(crate) fn assign(view: &Projection, keys: &[OperationId], sites: Option<&[Site]>)
    -> (r: (NodeMap, Result<(), (usize, DocumentError)>))
    requires view.can_lookup(), valid(view.document.arena.next_id, view.known@),
        keys@.no_duplicates(),
        sites.is_some() ==> ordered(sites.unwrap()@) && walk::keys(sites.unwrap()@) == keys@,
    ensures match r.1 {
        Ok(()) => {
            &&& prefix(*view, keys@, keys@.len() as int, r.0)
            &&& sites.is_some() ==> forall|i: int| 0 <= i < keys.len() ==>
                #[trigger] mapped_parent(*view, keys@, sites.unwrap()@, i, r.0)
        },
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
            sites.is_some() ==> ordered(sites.unwrap()@) && walk::keys(sites.unwrap()@) == keys@,
            supply(fresh, cursor(*view, keys@, i as int) as u64),
        decreases keys.len() - i,
    {
        if let Some(xs) = sites {
            assert(xs.len() == keys.len());
            let parent = parent_id(&ids, xs[i].1);
            proof {
                resolve_parent(*view, keys@, xs@, i as int, i as int, ids);
                assert(parent.is_ok());
                if let Some(k) = xs@[i as int].1 {
                    assert(parent == Ok(Some(number(*view, keys@, keys@.index_of(k)))));
                } else {
                    assert(parent == Ok(None));
                }
            }
        }
        let k = keys[i];
        let result = bind(view, &mut ids, k, &mut fresh, Ghost(keys@), i);
        if let Err(error) = result { return (ids, Err((i, error))); }
        i += 1;
    }
    proof {
        if sites.is_some() {
            let xs = sites.unwrap()@;
            assert forall|j: int| 0 <= j < keys.len() implies
                #[trigger] mapped_parent(*view, keys@, xs, j, ids) by {
                resolve_parent(*view, keys@, xs, j, i as int, ids);
            }
        }
    }
    (ids, Ok(()))
}
}
