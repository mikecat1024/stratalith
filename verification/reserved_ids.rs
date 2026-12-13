use crate::{Edit, NodeId, reservations::plan};
use vstd::prelude::*;

verus! {
pub(crate) open spec fn valid<K>(next: u64, known: Map<K, NodeId>) -> bool {
    &&& known.is_injective()
    &&& forall|k: K| #[trigger] known.contains_key(k) ==> known[k].0 < next
}

pub(crate) open spec fn extension<K>(
    next: u64, known: Map<K, NodeId>, fresh: Map<K, NodeId>,
) -> bool {
    let end = next + fresh.len();
    let all = known.union_prefer_right(fresh);
    &&& known.dom().disjoint(fresh.dom())
    &&& fresh.is_injective()
    &&& end <= u64::MAX
    &&& forall|k: K| #[trigger] fresh.contains_key(k) ==> next <= fresh[k].0 < end
    &&& known.submap_of(all)
    &&& fresh.submap_of(all)
    &&& valid(next, known) ==> valid(end as u64, all)
}

pub(crate) open spec fn covers<K>(
    known: Map<K, NodeId>, fresh: Map<K, NodeId>, keys: spec_fn(NodeId) -> Option<K>,
    xs: Seq<Edit>, n: int,
) -> bool {
    let all = known.union_prefer_right(fresh);
    &&& 0 <= n <= xs.len()
    &&& forall|i: int| 0 <= i < n ==> match #[trigger] xs[i] {
        Edit::InsertNode { id, .. } =>
            keys(id) matches Some(k) && all.contains_key(k) && all[k] == id,
        _ => true,
    }
    &&& forall|k: K| #[trigger] fresh.contains_key(k) ==> {
        &&& keys(fresh[k]) == Some(k)
        &&& exists|i: int| 0 <= i < n &&
            (#[trigger] xs[i] matches Edit::InsertNode { id, .. } && id == fresh[k])
    }
}

proof fn merge<K>(next: u64, known: Map<K, NodeId>, fresh: Map<K, NodeId>)
    requires
        known.dom().disjoint(fresh.dom()),
        fresh.is_injective(),
        next + fresh.len() <= u64::MAX,
        forall|k: K| #[trigger] fresh.contains_key(k) ==> next <= fresh[k].0 < next + fresh.len(),
    ensures extension(next, known, fresh),
{
    let all = known.union_prefer_right(fresh);
    assert(known.submap_of(all));
    assert(fresh.submap_of(all));
    if valid(next, known) {
        assert forall|x: K, y: K| all.contains_key(x) && all.contains_key(y)
            && #[trigger] all[x] == #[trigger] all[y] implies x == y by {
            if fresh.contains_key(x) {
                assert(fresh.contains_key(y));
            } else {
                assert(known.contains_key(x) && known.contains_key(y));
            }
        }
        assert(all.is_injective());
    }
}

pub(crate) proof fn establish<K>(
    next: u64, known: Map<K, NodeId>, keys: spec_fn(NodeId) -> Option<K>,
    xs: Seq<Edit>, n: int, fresh: Map<K, NodeId>,
)
    requires 0 <= n <= xs.len(), plan(next, known, keys, xs, n) == Ok(fresh),
    ensures extension(next, known, fresh), covers(known, fresh, keys, xs, n),
    decreases n,
{
    if n > 0 {
        let prior = plan(next, known, keys, xs, n-1);
        assert(prior.is_ok());
        let prefix = match prior { Ok(m) => m, Err(_) => return };
        establish(next, known, keys, xs, n-1, prefix);
        if let Edit::InsertNode { id, .. } = xs[n-1] {
            let key = keys(id).unwrap();
            if id.0 < next || prefix.contains_key(key) {
                assert(fresh == prefix);
            } else {
                assert(fresh == prefix.insert(key, id));
                assert(fresh.len() == prefix.len() + 1);
                assert forall|x: K, y: K| fresh.contains_key(x) && fresh.contains_key(y)
                    && #[trigger] fresh[x] == #[trigger] fresh[y] implies x == y by {
                    if x != key { assert(prefix.contains_key(x)); }
                    if y != key { assert(prefix.contains_key(y)); }
                }
                assert(fresh.is_injective());
            }
        }
        let all = known.union_prefer_right(fresh);
        assert(prefix.submap_of(fresh));
        assert(known.union_prefer_right(prefix).submap_of(all));
        assert forall|k: K| #[trigger] fresh.contains_key(k) implies {
            &&& keys(fresh[k]) == Some(k)
            &&& exists|i: int| 0 <= i < n &&
                (#[trigger] xs[i] matches Edit::InsertNode { id, .. } && id == fresh[k])
        } by {
            if prefix.contains_key(k) {
                let i = choose|i: int| 0 <= i < n-1 &&
                    (#[trigger] xs[i] matches Edit::InsertNode { id, .. } && id == prefix[k]);
                assert(xs[i] matches Edit::InsertNode { id, .. } && id == fresh[k]);
            } else {
                assert(xs[n-1] matches Edit::InsertNode { id, .. } && id == fresh[k]);
            }
        }
        assert forall|i: int| 0 <= i < n implies match #[trigger] xs[i] {
            Edit::InsertNode { id, .. } =>
                keys(id) matches Some(k) && all.contains_key(k) && all[k] == id,
            _ => true,
        } by {
            if let Edit::InsertNode { id, .. } = xs[i] {
                if i < n-1 {
                    assert(known.union_prefer_right(prefix).contains_key(keys(id).unwrap()));
                }
            }
        }
    }
    merge(next, known, fresh);
}
}
