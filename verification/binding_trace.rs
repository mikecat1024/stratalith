use crate::{NodeId, NodeMap, OperationId};
use vstd::{prelude::*, std_specs::iter::IteratorSpec};

verus! {
pub(crate) type Pair = (NodeId, OperationId);
pub(crate) type Trace = (Seq<NodeMap>, Seq<bool>);

// A request must agree with each accepted pair on both endpoints or neither.
// A conflict never reserves the otherwise free endpoint.
pub(crate) open spec fn accepts(r: Set<Pair>, p: Pair) -> bool {
    forall|q: Pair| #[trigger] r.contains(q) ==> ((q.0 == p.0) == (q.1 == p.1))
}

pub(crate) open spec fn pairs(xs: Seq<Pair>, n: int) -> Set<Pair>
    decreases n,
{
    if n <= 0 { Set::empty() } else {
        let r = pairs(xs, n-1);
        if accepts(r, xs[n-1]) { r.insert(xs[n-1]) } else { r }
    }
}

pub(crate) open spec fn exact(ids: NodeMap, r: Set<Pair>) -> bool {
    &&& ids.valid()
    &&& forall|p: Pair| {
        let present = #[trigger] r.contains(p);
        &&& present == (ids.key(p.0) == Some(p.1))
        &&& present == (ids.back(p.1) == Some(p.0))
    }
}

pub(crate) open spec fn trace(xs: Seq<Pair>, t: Trace) -> bool {
    &&& t.0.len() == t.1.len()+1 && t.1.len() <= xs.len()
    &&& forall|i: int| 0 <= i < t.0.len() ==> exact(#[trigger] t.0[i], pairs(xs, i))
    &&& forall|i: int| 0 <= i < t.1.len() ==> {
        let ok = #[trigger] t.1[i];
        &&& ok == accepts(pairs(xs, i), xs[i])
        &&& !ok || pairs(xs, i).contains(xs[i]) ==> t.0[i+1] == t.0[i]
    }
}

pub(crate) open spec fn consistent(xs: Seq<Pair>) -> bool {
    forall|i: int, j: int| 0 <= i < xs.len() && 0 <= j < xs.len() ==> {
        let p = #[trigger] xs[i];
        let q = #[trigger] xs[j];
        (p.0 == q.0) == (p.1 == q.1)
    }
}

pub(crate) open spec fn installed(xs: Seq<Pair>, ids: NodeMap) -> bool {
    forall|i: int| 0 <= i < xs.len() ==> {
        let p = #[trigger] xs[i];
        &&& ids.key(p.0) == Some(p.1)
        &&& ids.back(p.1) == Some(p.0)
    }
}

proof fn decision(ids: NodeMap, r: Set<Pair>, p: Pair)
    requires exact(ids, r),
    ensures ids.can_bind(p.0, p.1) == accepts(r, p),
{
    if ids.can_bind(p.0, p.1) {
        assert(r.contains(p) == (ids.key(p.0) == Some(p.1)));
        assert forall|q: Pair| #[trigger] r.contains(q) implies
            ((q.0 == p.0) == (q.1 == p.1)) by {}
    } else if accepts(r, p) {
        if let Some(k) = ids.key(p.0) { assert(r.contains((p.0, k))); }
        if let Some(i) = ids.back(p.1) { assert(r.contains((i, p.1))); }
    }
}

proof fn advance(a: NodeMap, b: NodeMap, r: Set<Pair>, p: Pair)
    requires exact(a, r), accepts(r, p), b.valid(), a.bound(b, p.0, p.1),
    ensures exact(b, r.insert(p)),
{
    assert forall|q: Pair| {
        let present = #[trigger] r.insert(p).contains(q);
        &&& present == (b.key(q.0) == Some(q.1))
        &&& present == (b.back(q.1) == Some(q.0))
    } by {
        assert(r.contains(q) == (a.key(q.0) == Some(q.1)));
    }
}

proof fn append(xs: Seq<Pair>, t: Trace, b: NodeMap, ok: bool)
    requires trace(xs, t), t.1.len() < xs.len(), b.valid(), ({
        let a = t.0.last();
        let p = xs[t.1.len() as int];
        &&& ok == a.can_bind(p.0, p.1)
        &&& !ok || a.key(p.0).is_some() ==> b == a
        &&& ok ==> a.bound(b, p.0, p.1)
    }),
    ensures trace(xs, (t.0.push(b), t.1.push(ok))),
{
    let n = t.1.len() as int;
    let a = t.0.last();
    let p = xs[n];
    let r = pairs(xs, n);
    assert(t.0[n] == a);
    decision(a, r, p);
    if ok { advance(a, b, r, p); }
    assert(exact(b, pairs(xs, n+1)));
    assert forall|i: int| 0 <= i < t.0.push(b).len() implies
        exact(#[trigger] t.0.push(b)[i], pairs(xs, i)) by {
        if i <= n { assert(t.0.push(b)[i] == t.0[i]); }
    }
    assert forall|i: int| 0 <= i < t.1.push(ok).len() implies {
        let reply = #[trigger] t.1.push(ok)[i];
        &&& reply == accepts(pairs(xs, i), xs[i])
        &&& !reply || pairs(xs, i).contains(xs[i]) ==> t.0.push(b)[i+1] == t.0.push(b)[i]
    } by {
        if i < n { assert(t.1.push(ok)[i] == t.1[i]); }
        else { assert(r.contains(p) == (a.key(p.0) == Some(p.1))); }
    }
}

proof fn origin(xs: Seq<Pair>, n: int, p: Pair)
    requires 0 <= n <= xs.len(), pairs(xs, n).contains(p),
    ensures xs.contains(p),
    decreases n,
{
    if n > 0 && xs[n-1] != p { origin(xs, n-1, p); }
}

proof fn complete(xs: Seq<Pair>, n: int)
    requires consistent(xs), 0 <= n <= xs.len(),
    ensures forall|i: int| 0 <= i < n ==> pairs(xs, n).contains(#[trigger] xs[i]),
    decreases n,
{
    if n > 0 {
        complete(xs, n-1);
        let r = pairs(xs, n-1);
        let p = xs[n-1];
        assert forall|q: Pair| #[trigger] r.contains(q) implies
            ((q.0 == p.0) == (q.1 == p.1)) by {
            origin(xs, n-1, q);
            let i = xs.index_of(q);
            assert(xs[i] == q);
        }
        assert(pairs(xs, n) == r.insert(p));
    }
}

// Exercise both lookup directions on the real map after every request.
// Only the proof retains the intermediate maps and replies.
pub(crate) fn build(inputs: Vec<Pair>) -> (out: (NodeMap, Ghost<Trace>))
    ensures
        out.0.valid(), trace(inputs@, out.1@),
        out.1@.1.len() == inputs@.len(), out.1@.0.last() == out.0,
        exact(out.0, pairs(inputs@, inputs@.len() as int)),
        consistent(inputs@) ==> installed(inputs@, out.0),
        forall|id: NodeId| (#[trigger] out.0.key(id)).is_some() ==>
            inputs@.contains((id, out.0.key(id).unwrap())),
{
    let mut ids = NodeMap::default();
    let mut iter = inputs.into_iter();
    let ghost mut t: Trace = (seq![ids], seq![]);
    loop
        invariant
            trace(inputs@, t), ids.valid(), t.0.last() == ids,
            iter.obeys_prophetic_iter_laws(), iter.remaining() == inputs@.skip(t.1.len() as int),
        decreases inputs@.len() - t.1.len(),
    {
        let ghost n = t.1.len() as int;
        let Some((id, key)) = iter.next() else {
            proof {
                assert(n == inputs@.len());
                assert(t.0[n] == ids);
                assert(exact(ids, pairs(inputs@, n)));
                if consistent(inputs@) {
                    complete(inputs@, n);
                    assert(installed(inputs@, ids));
                }
                assert forall|i: NodeId| (#[trigger] ids.key(i)).is_some() implies
                    inputs@.contains((i, ids.key(i).unwrap())) by {
                    origin(inputs@, n, (i, ids.key(i).unwrap()));
                }
            }
            return (ids, Ghost(t));
        };
        let ok = ids.bind(id, key);
        let shared = ids.shared_id(id);
        let local = ids.local_id(key);
        proof {
            assert(ok == (shared == Some(key) && local == Some(id)));
            assert(inputs@[n] == (id, key));
            append(inputs@, t, ids, ok);
            t = (t.0.push(ids), t.1.push(ok));
            assert(iter.remaining() =~= inputs@.skip(n+1));
        }
    }
}
}
