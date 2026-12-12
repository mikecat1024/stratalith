use crate::{Document, NodeId, NodeKind, kind::block_kind, payload_injective::same,
    restore_model::{Walk, aligned, matches_node}};
use vstd::prelude::*;

verus! {
pub(crate) open spec fn block(doc: Document, ids: Walk, i: int) -> bool {
    block_kind(doc.arena.nodes@[ids[i].0].kind)
}

// Snapshot ordinals count all preceding blocks, including non-editable containers.
pub(crate) open spec fn rank(doc: Document, ids: Walk, i: int) -> nat
    decreases i,
{
    if i <= 0 { 0 } else {
        rank(doc, ids, i - 1) + if block(doc, ids, i - 1) { 1nat } else { 0nat }
    }
}

pub(crate) proof fn bound(doc: Document, ids: Walk, i: int)
    requires 0 <= i <= ids.len(),
    ensures rank(doc, ids, i) <= i,
    decreases i,
{
    if i > 0 { bound(doc, ids, i - 1); }
}

proof fn strict(doc: Document, ids: Walk, i: int, j: int)
    requires 0 <= i < j <= ids.len(), block(doc, ids, i),
    ensures rank(doc, ids, i) < rank(doc, ids, j),
    decreases j - i,
{
    if i + 1 < j { strict(doc, ids, i, j - 1); }
}

pub(crate) proof fn unique(doc: Document, ids: Walk, i: int, j: int)
    requires 0 <= i < ids.len(), 0 <= j < ids.len(), block(doc, ids, i), block(doc, ids, j),
        rank(doc, ids, i) == rank(doc, ids, j),
    ensures i == j,
{
    if i < j { strict(doc, ids, i, j); }
    if j < i { strict(doc, ids, j, i); }
}

proof fn classification(a: NodeKind, b: NodeKind)
    requires same(a, b),
    ensures block_kind(a) == block_kind(b),
{
}

pub(crate) proof fn same_rank(src: Document, ids: Walk, dst: Document, i: int)
    requires aligned(src, ids, dst, ids.len() as int), ids.len() <= u32::MAX,
        0 <= i <= ids.len(),
    ensures rank(src, ids, i) == rank(dst, Seq::new(ids.len(), |j: int| NodeId(j as u64)), i),
        i < ids.len() ==> block(src, ids, i) == block(dst, Seq::new(ids.len(), |j: int| NodeId(j as u64)), i),
    decreases i,
{
    hide(same);
    if i > 0 { same_rank(src, ids, dst, i - 1); }
    if i < ids.len() {
        assert(matches_node(src, ids, dst, i));
        classification(src.arena.nodes@[ids[i].0].kind, dst.arena.nodes@[i as u64].kind);
    }
}
}
