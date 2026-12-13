use crate::{
    NodeId, NodeKind, diff::Diff, forest::{edge, forest}, numbering::number,
    propose::{Sites, decision, history, parent}, relocate::siblings, replay_layout::walk::keys,
    replica_write::Projection, wrap::sound,
};
use vstd::prelude::*;

verus! {
pub(crate) open spec fn stays(
    v: Projection, s: Sites, k: Seq<NodeKind>, h: Seq<Diff>, i: int,
) -> bool {
    h[i].reusable(v.document, number(v, keys(s), i), parent(v, s, i), k[i])
}

// Visiting other parents can interleave with visiting siblings. No visit
// lowers any parent's minimum or withdraws an earlier decision to retain.
proof fn monotone(
    v: Projection, s: Sites, k: Seq<NodeKind>, h: Seq<Diff>, i: int, j: int,
)
    requires history(v, s, k, h, s.len() as int), 0 <= i <= j <= s.len(),
    ensures
        forall|p: Option<NodeId>| h[i].at(p).1 <= (#[trigger] h[j].at(p)).1,
        forall|x: u64| #[trigger] h[i].keep().contains_key(x) ==> h[j].keep().contains_key(x),
    decreases j - i,
{
    if i == j { return; }
    monotone(v, s, k, h, i, j-1);
    assert(decision(v, s, k, h, j-1));
    assert forall|p: Option<NodeId>| h[i].at(p).1 <= (#[trigger] h[j].at(p)).1 by {
        assert(h[i].at(p).1 <= h[j-1].at(p).1);
        if p != parent(v, s, j-1) { assert(h[j].at(p) == h[j-1].at(p)); }
    }
    assert forall|x: u64| #[trigger] h[i].keep().contains_key(x)
        implies h[j].keep().contains_key(x) by {
        assert(h[j-1].keep().contains_key(x));
    }
}

pub(crate) proof fn priority(
    v: Projection, s: Sites, k: Seq<NodeKind>, h: Seq<Diff>, i: int, j: int,
)
    requires sound(v.document), history(v, s, k, h, s.len() as int), 0 <= i < j < s.len(),
        stays(v, s, k, h, i), stays(v, s, k, h, j), parent(v, s, i) == parent(v, s, j),
    ensures ({
        let a = number(v, keys(s), i);
        let b = number(v, keys(s), j);
        let old = siblings(v.document.arena.nodes@, v.document.blocks@, parent(v, s, i));
        &&& h.last().keep().contains_key(a.0) && h.last().keep().contains_key(b.0)
        &&& old.contains(a) && old.contains(b) && old.index_of(a) < old.index_of(b)
    }),
{
    let a = number(v, keys(s), i);
    let b = number(v, keys(s), j);
    let p = parent(v, s, i);
    let m = v.document.arena.nodes@;
    let old = siblings(m, v.document.blocks@, p);
    if let Some(id) = p {
        let d = choose|d: Map<u64, nat>| #[trigger] forest(m, d);
        assert(edge(m, id.0, a, d));
        assert(edge(m, id.0, b, d));
    }
    assert(old.contains(a) && old.contains(b));
    assert(decision(v, s, k, h, i));
    assert(h[i+1].at(p).1 == old.index_of(a) + 1);
    assert(h[i+1].keep().contains_key(a.0));
    monotone(v, s, k, h, i+1, j);
    assert(h[i+1].at(p).1 <= h[j].at(p).1);
    assert(h[j].at(p).1 <= old.index_of(b));
    assert(decision(v, s, k, h, j));
    assert(h[j+1].keep().contains_key(a.0) && h[j+1].keep().contains_key(b.0));
    monotone(v, s, k, h, j+1, s.len() as int);
    assert(h.last() == h[s.len() as int]);
}
}
