use crate::order::order;
use crate::payload_injective::same;
use crate::restore_equiv::renamed;
use crate::restore_model::{Plan, Walk, aligned, describes, entry, matches_node, original, placed};
use crate::{Document, NodeId, NodeKind, layout};
use vstd::prelude::*;

verus! {
pub(crate) open spec fn serial(ids: Walk) -> Walk {
    Seq::new(ids.len(), |i: int| NodeId(i as u64))
}

// The wire representation uses preorder ordinals. Only the lookup table
// changes when the decoder allocates a fresh document in that order.
pub(crate) open spec fn reindex(plan: Plan) -> Plan {
    Plan { ids: serial(plan.ids), todo: plan.todo, orders: plan.orders, body: plan.body }
}

pub(crate) proof fn payload(a: NodeKind, b: NodeKind)
    requires same(a, b),
    ensures
        layout::fits(a) == layout::fits(b),
        layout::bytes(a) == layout::bytes(b),
        crate::kind::block_kind(a) == crate::kind::block_kind(b),
{
    hide(crate::reader::encoded);
    hide(crate::reader::fits);
    if a == b { return; }
    match a {
        NodeKind::BlockHtml(_) => { assert(b is BlockHtml); },
        NodeKind::CodeBlock(_) => { assert(b is CodeBlock); },
        NodeKind::Text(_) => { assert(b is Text); },
        NodeKind::Code(_) => { assert(b is Code); },
        NodeKind::InlineHtml(_) => { assert(b is InlineHtml); },
        NodeKind::Link(_) => { assert(b is Link); },
        NodeKind::Image(_) => { assert(b is Image); },
        _ => {},
    }
}

proof fn translated(src: Document, plan: Plan, dst: Document, i: int)
    requires
        0 <= i < plan.ids.len() <= u32::MAX,
        plan.ids.no_duplicates(),
        entry(src, plan, i),
        matches_node(src, plan.ids, dst, i),
        renamed(src, plan.ids, order(dst)),
    ensures entry(dst, reindex(plan), i),
{
    hide(same);
    hide(layout::fits);
    hide(layout::bytes);
    let ids = plan.ids;
    let fresh = serial(ids);
    let id = ids[i];
    let x = NodeId(i as u64);
    let a = src.arena.nodes@[id.0];
    let b = dst.arena.nodes@[x.0];
    let (p, k) = plan.todo[i][0];
    assert(fresh[i] == x);
    if let Some(t) = p {
        let q = b.parent.unwrap();
        assert(ids[t.0 as int] == ids[q.0 as int]);
        assert(t.0 == q.0);
        assert(fresh[t.0 as int] == t);
    }
    assert(b.parent == p);
    assert(original(fresh, p) == p);

    let before = order(src)[original(ids, p)];
    let after = order(dst)[p];
    assert(after.len() == before.len());
    let y = after[k as int];
    assert(ids[y.0 as int] == before[k as int]);
    assert(ids[y.0 as int] == ids[i]);
    assert(y.0 == i);
    assert(y == x);

    assert(original(ids, Some(x)) == Some(id));
    assert(order(dst)[Some(x)].len() == order(src)[Some(id)].len());
    assert(b.children@.len() == a.children@.len());
    assert(placed(dst, fresh, plan.todo, plan.orders, i));
    payload(a.kind, b.kind);
}

pub(crate) proof fn restored(src: Document, plan: Plan, raw: Seq<u8>, dst: Document)
    requires
        describes(src, plan, raw),
        aligned(src, plan.ids, dst, plan.ids.len() as int),
        order(dst) == plan.orders.last(),
    ensures describes(dst, reindex(plan), raw),
{
    hide(layout::fits);
    hide(layout::bytes);
    crate::restore_order::finish(src, plan, raw);
    assert(renamed(src, plan.ids, order(dst)));
    assert(order(dst)[None].len() == order(src)[None].len());
    assert(dst.blocks@.len() == src.blocks@.len());

    let xs = serial(plan.ids);
    let n = dst.arena.nodes@;
    assert forall|i: int, j: int| 0 <= i < j < xs.len() implies
        #[trigger] xs[i] != #[trigger] xs[j] by {
        assert(xs[i].0 == i && xs[j].0 == j);
    }
    assert(xs.no_duplicates());
    assert forall|k: u64| #[trigger] n.contains_key(k) == xs.contains(NodeId(k)) by {
        if n.contains_key(k) {
            assert(k < dst.arena.next_id);
            assert(xs[k as int] == NodeId(k));
        }
        if xs.contains(NodeId(k)) {
            let i = xs.index_of(NodeId(k));
            assert(xs[i] == NodeId(k));
            assert(i == k);
            assert(matches_node(src, plan.ids, dst, i));
        }
    }
    assert forall|i: int| 0 <= i < xs.len() implies #[trigger] entry(dst, reindex(plan), i) by {
        assert(entry(src, plan, i));
        assert(matches_node(src, plan.ids, dst, i));
        translated(src, plan, dst, i);
    }
}
}
