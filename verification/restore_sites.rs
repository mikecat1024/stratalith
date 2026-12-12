use crate::cursor::{atomic, node_width};
use crate::forest::children;
use crate::order::order;
use crate::resolve_choice::Site;
use crate::resolve_scan::sites;
use crate::restore_equiv::renamed;
use crate::restore_model::{Plan, Walk, aligned, describes, live_before, matches_node, original};
use crate::restore_reindex::reindex;
use crate::restore_width::{classification, paired, size, stacks};
use crate::traversal::advance;
use crate::{Document, NodeId};
use vstd::prelude::*;

verus! {
pub(crate) open spec fn correspond(ids: Walk, a: Seq<Site>, b: Seq<Site>) -> bool {
    &&& a.len() == b.len()
    &&& forall|j: int| 0 <= j < b.len() ==> {
        let right = #[trigger] b[j];
        &&& right.0.0 < ids.len()
        &&& ids[right.0.0 as int] == a[j].0
        &&& right.1 == a[j].1 && right.2 == a[j].2
    }
}

proof fn prepend(ids: Walk, x: NodeId, y: NodeId, base: nat, width: nat, a: Seq<Site>, b: Seq<Site>)
    requires y.0 < ids.len(), ids[y.0 as int] == x, correspond(ids, a, b),
    ensures correspond(ids, seq![(x, base, width)] + a, seq![(y, base, width)] + b),
{
    let left = seq![(x, base, width)] + a;
    let right = seq![(y, base, width)] + b;
    assert forall|j: int| 0 <= j < right.len() implies {
        let r = #[trigger] right[j];
        &&& r.0.0 < ids.len()
        &&& ids[r.0.0 as int] == left[j].0
        &&& r.1 == left[j].1 && r.2 == left[j].2
    } by {
        if j > 0 {
            assert(right[j] == b[j-1]);
            assert(left[j] == a[j-1]);
        }
    }
}

// A pair of atomic nodes contributes a site at the same offset on each side.
// Containers contribute only their children, in the original sibling order.
proof fn walk(src: Document, ids: Walk, dst: Document, a: Walk, b: Walk, fuel: nat, base: nat)
    requires aligned(src, ids, dst, ids.len() as int), renamed(src, ids, order(dst)),
        paired(ids, a, b),
    ensures correspond(ids, sites(src.arena.nodes@, a, fuel, base), sites(dst.arena.nodes@, b, fuel, base)),
    decreases fuel,
{
    hide(crate::payload_injective::same);
    if fuel > 0 && b.len() > 0 {
        let m = src.arena.nodes@;
        let n = dst.arena.nodes@;
        let x = a.last();
        let y = b.last();
        assert(y.0 < ids.len() && ids[y.0 as int] == x);
        assert(matches_node(src, ids, dst, y.0 as int));
        classification(m[x.0].kind, n[y.0].kind);
        let expand = !atomic(m[x.0].kind);
        let w = node_width(m[x.0].kind);
        let u = children(m, x.0);
        let v = children(n, y.0);
        assert(live_before(Some(y), ids.len() as int));
        assert(original(ids, Some(y)) == Some(x));
        assert(order(src)[Some(x)] == u && order(dst)[Some(y)] == v);
        assert(paired(ids, u, v));
        stacks(ids, a, b, u, v, expand);
        let left = advance(m, a, expand);
        let right = advance(n, b, expand);
        let rest = (fuel - 1) as nat;
        walk(src, ids, dst, left, right, rest, base + w);
        if !expand {
            prepend(ids, x, y, base, w, sites(m, left, rest, base + w), sites(n, right, rest, base + w));
        }
    }
}

pub(crate) proof fn project(src: Document, plan: Plan, raw: Seq<u8>, dst: Document, x: NodeId, y: NodeId)
    requires
        describes(src, plan, raw), describes(dst, reindex(plan), raw),
        aligned(src, plan.ids, dst, plan.ids.len() as int), order(dst) == plan.orders.last(),
        y.0 < plan.ids.len(), plan.ids[y.0 as int] == x,
    ensures correspond(plan.ids,
        sites(src.arena.nodes@, seq![x], src.arena.nodes@.dom().len(), 0),
        sites(dst.arena.nodes@, seq![y], dst.arena.nodes@.dom().len(), 0)),
{
    size(src, plan, raw);
    size(dst, reindex(plan), raw);
    crate::restore_order::finish(src, plan, raw);
    assert(paired(plan.ids, seq![x], seq![y]));
    walk(src, plan.ids, dst, seq![x], seq![y], plan.ids.len(), 0);
}
}
