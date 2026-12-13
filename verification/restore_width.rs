use crate::{Document, NodeId, NodeKind, TextBlockPosition, ancestor::is_block,
    cursor::{atomic, node_width, pending_width, subtree_width}, forest::children, order::order,
    payload_injective::same, restore_equiv::renamed, restore_model::{Plan, Walk, aligned,
        describes, live_before, matches_node, original}, restore_reindex::reindex,
    traversal::advance, wrapping::in_bounds};
use vstd::prelude::*;

verus! {
pub(crate) proof fn size(doc: Document, plan: Plan, raw: Seq<u8>)
    requires describes(doc, plan, raw),
    ensures doc.arena.nodes@.dom().len() == plan.ids.len(),
{
    let ids = plan.ids;
    let keys = ids.map_values(|id: NodeId| id.0);
    let m = doc.arena.nodes@;
    ids.lemma_no_duplicates_injective(|id: NodeId| id.0);
    keys.unique_seq_to_set();
    keys.to_set_ensures();
    assert forall|k: u64| #[trigger] m.contains_key(k) == keys.to_set().contains(k) by {
        if m.contains_key(k) {
            let i = ids.index_of(NodeId(k));
            assert(ids[i] == NodeId(k));
            assert(keys[i] == k);
            assert(keys.contains(k));
        }
        if keys.to_set().contains(k) {
            let i = keys.index_of(k);
            assert(keys[i] == k);
            assert(ids[i] == NodeId(k));
            assert(ids.contains(NodeId(k)));
        }
    }
    assert(m.dom() =~= keys.to_set());
}

pub(crate) proof fn classification(a: NodeKind, b: NodeKind)
    requires same(a, b),
    ensures atomic(a) == atomic(b), node_width(a) == node_width(b), is_block(a) == is_block(b),
{
}

pub(crate) open spec fn paired(ids: Walk, a: Walk, b: Walk) -> bool {
    &&& a.len() == b.len()
    &&& forall|i: int| 0 <= i < b.len() ==>
        (#[trigger] b[i]).0 < ids.len() && ids[b[i].0 as int] == a[i]
}

// The cursor walk pushes children in reverse order and skips atomic subtrees.
pub(crate) proof fn stacks(ids: Walk, a: Walk, b: Walk, x: Walk, y: Walk, expand: bool)
    requires paired(ids, a, b), b.len() > 0, paired(ids, x, y),
    ensures paired(ids,
        if expand { a.drop_last() + x.reverse() } else { a.drop_last() },
        if expand { b.drop_last() + y.reverse() } else { b.drop_last() }),
{
    let left = if expand { a.drop_last() + x.reverse() } else { a.drop_last() };
    let right = if expand { b.drop_last() + y.reverse() } else { b.drop_last() };
    assert forall|i: int| 0 <= i < right.len() implies
        (#[trigger] right[i]).0 < ids.len() && ids[right[i].0 as int] == left[i] by {
        if i < b.len() - 1 {
            assert(right[i] == b[i] && left[i] == a[i]);
        } else {
            let j = right.len() - 1 - i;
            assert(right[i] == y[j] && left[i] == x[j]);
        }
    }
}

proof fn width(src: Document, ids: Walk, dst: Document, a: Walk, b: Walk, fuel: nat)
    requires aligned(src, ids, dst, ids.len() as int), renamed(src, ids, order(dst)),
        paired(ids, a, b),
    ensures pending_width(src.arena.nodes@, a, fuel) == pending_width(dst.arena.nodes@, b, fuel),
    decreases fuel,
{
    hide(same);
    if fuel > 0 && b.len() > 0 {
        let m = src.arena.nodes@;
        let n = dst.arena.nodes@;
        let u = a.last();
        let v = b.last();
        let p = Some(v);
        assert(v.0 < ids.len() && ids[v.0 as int] == u);
        assert(matches_node(src, ids, dst, v.0 as int));
        classification(m[u.0].kind, n[v.0].kind);
        let expand = !atomic(m[u.0].kind);
        let x = children(m, u.0);
        let y = children(n, v.0);
        assert(live_before(p, ids.len() as int));
        assert(original(ids, p) == Some(u));
        assert(order(src)[Some(u)] == x && order(dst)[p] == y);
        assert(paired(ids, x, y));
        stacks(ids, a, b, x, y, expand);
        width(src, ids, dst, advance(m, a, expand), advance(n, b, expand), (fuel - 1) as nat);
    }
}

pub(crate) proof fn endpoint(
    src: Document, plan: Plan, raw: Seq<u8>, dst: Document, p: TextBlockPosition, q: TextBlockPosition,
)
    requires describes(src, plan, raw), describes(dst, reindex(plan), raw),
        aligned(src, plan.ids, dst, plan.ids.len() as int), order(dst) == plan.orders.last(),
        in_bounds(src, p), q.block.0 < plan.ids.len(), plan.ids[q.block.0 as int] == p.block,
        q.offset == p.offset,
    ensures in_bounds(dst, q),
{
    hide(same);
    size(src, plan, raw);
    size(dst, reindex(plan), raw);
    crate::restore_order::finish(src, plan, raw);
    assert(matches_node(src, plan.ids, dst, q.block.0 as int));
    classification(src.arena.nodes@[p.block.0].kind, dst.arena.nodes@[q.block.0].kind);
    width(src, plan.ids, dst, seq![p.block], seq![q.block], plan.ids.len());
    assert(subtree_width(src.arena.nodes@, p.block) == subtree_width(dst.arena.nodes@, q.block));
}
}
