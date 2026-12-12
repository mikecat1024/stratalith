use crate::{Document, NodeId, NodeKind, forest::{edge, forest},
    kind::{accepts_child, block_kind, children_of}, order::order,
    payload_injective::same, placement::{inside_link, placement},
    placement_invariant::allowed,
    restore_model::{Walk, aligned, live_before, matches_node, original},
    wrap::sound};
use vstd::prelude::*;

verus! {
proof fn classification(a: NodeKind, b: NodeKind)
    requires same(a, b),
    ensures block_kind(a) == block_kind(b), children_of(a) == children_of(b),
        (a is ListItem) == (b is ListItem), (a is Link) == (b is Link),
        (a is Image) == (b is Image),
{
}

// The source IDs can have any allocation order. Restored parent IDs are
// strictly earlier in preorder, including ancestors hidden by an image.
proof fn context(
    src: Document, ids: Walk, dst: Document, i: int, id: NodeId,
    rank: Map<u64, nat>, d: Map<u64, nat>,
)
    requires aligned(src, ids, dst, i), id.0 < i,
        forest(src.arena.nodes@, rank), forest(dst.arena.nodes@, d),
    ensures inside_link(src.arena.nodes@, rank, ids[id.0 as int])
        == inside_link(dst.arena.nodes@, d, id),
    decreases id.0,
{
    hide(same);
    let m = src.arena.nodes@;
    let n = dst.arena.nodes@;
    let old_id = ids[id.0 as int];
    assert(matches_node(src, ids, dst, id.0 as int));
    classification(m[old_id.0].kind, n[id.0].kind);
    if let Some(parent) = n[id.0].parent {
        let old_parent = ids[parent.0 as int];
        assert(m[old_id.0].parent == Some(old_parent));
        assert(edge(m, old_parent.0, old_id, rank));
        assert(edge(n, parent.0, id, d));
        context(src, ids, dst, i, parent, rank, d);
    }
}

pub(crate) proof fn legal(
    src: Document, ids: Walk, dst: Document, i: int, p: Option<NodeId>,
    index: usize, kind: NodeKind, d: Map<u64, nat>,
)
    requires sound(src), aligned(src, ids, dst, i), i < ids.len(), live_before(p, i),
        src.arena.nodes@.contains_key(ids[i].0),
        src.arena.nodes@[ids[i].0].parent == original(ids, p),
        same(src.arena.nodes@[ids[i].0].kind, kind),
        index == order(dst)[p].len(), forest(dst.arena.nodes@, d),
    ensures placement(dst, d, p, index, kind) == Ok(()),
{
    hide(same);
    let m = src.arena.nodes@;
    let n = dst.arena.nodes@;
    let old_node = m[ids[i].0];
    let rank = choose|r: Map<u64, nat>| #[trigger] forest(m, r);
    assert(allowed(m, rank, old_node.parent, old_node.kind));
    classification(old_node.kind, kind);
    if let Some(parent) = p {
        let old_parent = ids[parent.0 as int];
        assert(matches_node(src, ids, dst, parent.0 as int));
        classification(m[old_parent.0].kind, n[parent.0].kind);
        assert(accepts_child(n[parent.0].kind, kind));
        context(src, ids, dst, i, parent, rank, d);
    }
    assert(allowed(n, d, p, kind));
}
}
