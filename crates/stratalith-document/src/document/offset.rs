use super::{cursor, node::Node, store::Store};
use crate::{Affinity, NodeId, NodeKind, TextBlockPosition};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {
pub(super) open spec fn hit(
    m: Map<u64, Node<NodeKind>>, block: NodeId, id: NodeId, offset: usize,
) -> bool {
    exists|seen: Seq<NodeId>, stacks: Seq<Seq<NodeId>>, choices: Seq<bool>|
        #[trigger] cursor::before_target(m, block, id, offset, seen, stacks, choices)
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        arena.indexed(), arena.nodes@.contains_key(block.0),
        exists|d: Map<u64, nat>| #[trigger] crate::forest::forest(arena.nodes@, d),
        cursor::subtree_width(arena.nodes@, block) <= usize::MAX,
    ensures
        r.is_some() == cursor::lookup(arena.nodes@, block, Some(id)).is_some(),
        r.is_some() ==> hit(arena.nodes@, block, id, r.unwrap().offset),
        r.is_none() ==> exists|seen: Seq<NodeId>, stacks: Seq<Seq<NodeId>>, choices: Seq<bool>|
            #[trigger] cursor::finished(arena.nodes@, block,
                cursor::subtree_width(arena.nodes@, block) as usize, seen, stacks, choices)
            && !seen.contains(id),
        r.is_some() ==> arena.nodes@.contains_key(id.0) && r.unwrap().block == block
            && r.unwrap().affinity == Affinity::Downstream
            && r.unwrap().offset == cursor::lookup(arena.nodes@, block, Some(id)).unwrap()
            && r.unwrap().offset + cursor::node_width(arena.nodes@[id.0].kind)
                <= cursor::subtree_width(arena.nodes@, block),
))]
pub(super) fn position(
    arena: &Store<Node<NodeKind>>,
    block: NodeId,
    id: NodeId,
) -> Option<TextBlockPosition> {
    let (offset, found) = cursor::scan(arena, block, Some(id));
    if found {
        #[cfg(verus_keep_ghost)]
        proof! {
            let m = arena.nodes@;
            let (seen, stacks, choices) = choose|seen: Seq<NodeId>, stacks: Seq<Seq<NodeId>>, choices: Seq<bool>|
                #[trigger] cursor::before_target(m, block, Some(id).unwrap(), offset, seen, stacks, choices);
            assert(cursor::before_target(m, block, id, offset, seen, stacks, choices));
            assert(hit(m, block, id, offset));
        }
        Some(TextBlockPosition { block, offset, affinity: Affinity::Downstream })
    } else {
        #[cfg(verus_keep_ghost)]
        proof! {
            let m = arena.nodes@;
            let (seen, stacks, choices) = choose|seen: Seq<NodeId>, stacks: Seq<Seq<NodeId>>, choices: Seq<bool>|
                #[trigger] cursor::finished(m, block, offset, seen, stacks, choices)
                && (Some(id).is_some() ==> !seen.contains(Some(id).unwrap()));
            assert(cursor::finished(m, block, cursor::subtree_width(m, block) as usize, seen, stacks, choices));
            assert(!seen.contains(id));
        }
        None
    }
}
