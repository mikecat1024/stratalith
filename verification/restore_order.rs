use crate::forest::{forest, sibling_membership};
use crate::order::order;
use crate::restore_equiv::renamed;
use crate::restore_model::{Plan, Walk, describes, entry, live_before, original};
use crate::{Document, NodeId};
use vstd::prelude::*;

verus! {
proof fn same_parent(ids: Walk, p: Option<NodeId>, q: Option<NodeId>)
    requires ids.no_duplicates(), live_before(p, ids.len() as int), live_before(q, ids.len() as int),
        original(ids, p) == original(ids, q),
    ensures p == q,
{
    if let Some(x) = p {
        let y = q.unwrap();
        assert(ids[x.0 as int] == ids[y.0 as int]);
        assert(x.0 == y.0);
    }
}

// For a fixed parent, keep the exact prefix of its original children
// and account for every child already visited in the preorder walk.
proof fn prefix(src: Document, plan: Plan, raw: Seq<u8>, p: Option<NodeId>, i: int)
    requires describes(src, plan, raw), live_before(p, plan.ids.len() as int), 0 <= i <= plan.ids.len(),
    ensures ({
        let ids = plan.ids;
        let before = order(src)[original(ids, p)];
        let out = plan.orders[i][p];
        &&& out.len() <= before.len()
        &&& forall|k: int| 0 <= k < out.len() ==> {
            let child = #[trigger] out[k];
            &&& child.0 < i
            &&& ids[child.0 as int] == before[k]
        }
        &&& forall|j: int| 0 <= j < i &&
            src.arena.nodes@[(#[trigger] ids[j]).0].parent == original(ids, p)
            ==> out.contains(NodeId(j as u64))
    }),
    decreases i,
{
    if i == 0 {
        assert(plan.orders[0][p].len() == 0);
        return;
    }
    let ids = plan.ids;
    let m = src.arena.nodes@;
    let before = order(src)[original(ids, p)];
    let at = i - 1;
    prefix(src, plan, raw, p, at);
    assert(entry(src, plan, at));
    let q = plan.todo[at][0].0;
    let prior = plan.orders[at][p];
    let out = plan.orders[i][p];
    if p == q {
        assert(prior.len() < before.len());
        assert(before[prior.len() as int] == ids[at]);
        assert(out =~= prior.push(NodeId(at as u64)));
    } else {
        assert(out == prior);
    }
    assert forall|k: int| 0 <= k < out.len() implies {
        let child = #[trigger] out[k];
        &&& child.0 < i
        &&& ids[child.0 as int] == before[k]
    } by {
        if k < prior.len() { assert(out[k] == prior[k]); }
        else { assert(out[k] == NodeId(at as u64)); }
    }
    assert forall|j: int| 0 <= j < i && m[(#[trigger] ids[j]).0].parent == original(ids, p)
        implies out.contains(NodeId(j as u64)) by {
        let child = NodeId(j as u64);
        if j == at {
            same_parent(ids, p, q);
            assert(out[prior.len() as int] == child);
        } else {
            assert(prior.contains(child));
            assert(out[prior.index_of(child)] == child);
        }
    }
}

pub(crate) proof fn finish(src: Document, plan: Plan, raw: Seq<u8>)
    requires describes(src, plan, raw),
    ensures renamed(src, plan.ids, plan.orders.last()),
{
    let ids = plan.ids;
    let m = src.arena.nodes@;
    let d = choose|d: Map<u64, nat>| #[trigger] forest(m, d);
    let out = plan.orders.last();
    assert forall|p: Option<NodeId>| live_before(p, ids.len() as int) implies {
        let before = order(src)[original(ids, p)];
        &&& (#[trigger] out[p]).len() == before.len()
        &&& forall|k: int| 0 <= k < out[p].len() ==> {
            let child = #[trigger] out[p][k];
            &&& child.0 < ids.len()
            &&& ids[child.0 as int] == before[k]
        }
    } by {
        prefix(src, plan, raw, p, ids.len() as int);
        let parent = original(ids, p);
        let before = order(src)[parent];
        let n = out[p].len() as int;
        if n < before.len() {
            // A missing next child is live, so the walk has already
            // visited it. Its earlier occurrence would be a duplicate.
            let child = before[n];
            sibling_membership(m, src.blocks@, d, parent, child);
            assert(before.contains(child));
            assert(m.contains_key(child.0) && m[child.0].parent == parent);
            assert(ids.contains(child));
            let j = ids.index_of(child);
            assert(ids[j] == child);
            let fresh = NodeId(j as u64);
            assert(out[p].contains(fresh));
            let k = out[p].index_of(fresh);
            assert(out[p][k] == fresh);
            assert(before[k] == child);
            assert(before[k] != before[n]);
        }
    }
}
}
