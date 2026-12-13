use crate::order::order;
use crate::payload_injective::same;
use crate::restore_model::{Walk, aligned, live_before, matches_node, original};
use crate::snapshot_shape::{State, step};
use crate::wrap::sound;
use crate::{Document, NodeId, NodeKind};
use vstd::prelude::*;

verus! {
pub(crate) proof fn base(src: Document, ids: Walk, doc: Document)
    requires sound(doc), doc.arena.next_id == 0, doc.arena.nodes@ == Map::empty(),
        doc.blocks@.len() == 0,
    ensures aligned(src, ids, doc, 0),
        order(doc) == IMap::new(|_: Option<NodeId>| true, |_: Option<NodeId>| Seq::<NodeId>::empty()),
{
    assert(doc.blocks@ =~= seq![]);
    assert forall|p: Option<NodeId>| #[trigger] order(doc)[p] == seq![] by {
        if let Some(id) = p { assert(!doc.arena.nodes@.contains_key(id.0)); }
    }
    assert(order(doc) =~= IMap::new(|_: Option<NodeId>| true, |_: Option<NodeId>| Seq::<NodeId>::empty()));
}

// A step can extend the parent's child list, but retains every earlier
// node's kind and parent. The new ID is the next preorder position.
pub(crate) proof fn advance(
    src: Document, ids: Walk, i: int, before: State, after: State, item: (NodeKind, u32),
)
    requires
        aligned(src, ids, before.1, i), i < ids.len(), step(before, after, item),
        live_before(before.2[0].0, i),
        src.arena.nodes@.contains_key(ids[i].0),
        src.arena.nodes@[ids[i].0].parent == original(ids, before.2[0].0),
        same(src.arena.nodes@[ids[i].0].kind, item.0),
    ensures aligned(src, ids, after.1, i + 1),
{
    let m = before.1.arena.nodes@;
    let n = after.1.arena.nodes@;
    assert forall|j: int| 0 <= j < i + 1 implies #[trigger] matches_node(src, ids, after.1, j) by {
        let k = j as u64;
        if j < i {
            assert(matches_node(src, ids, before.1, j));
            assert(m.contains_key(k));
            assert(n[k].kind == m[k].kind && n[k].parent == m[k].parent);
        } else {
            assert(k == before.1.arena.next_id);
            assert(n.dom().contains(k));
            assert(n[k].kind == item.0 && n[k].parent == before.2[0].0);
        }
    }
}
}
