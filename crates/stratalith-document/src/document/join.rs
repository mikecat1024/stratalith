use super::{id::NodeId, node::Node, prune, store::Store};
use crate::remap::Change;
#[cfg(verus_keep_ghost)]
use crate::{forest::*, relocate::siblings};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {
pub(super) open spec fn adjacent<K>(
    m: Map<u64, Node<K>>, roots: Seq<NodeId>, left: NodeId, right: NodeId,
) -> bool {
    let list = siblings(m, roots, m[left.0].parent);
    &&& m[left.0].parent == m[right.0].parent
    &&& left != right
    &&& list.index_of_first(right) == Some(list.index_of_first(left).unwrap() + 1)
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        arena.indexed(), arena.nodes@.contains_key(left.0), arena.nodes@.contains_key(right.0),
        roots_match(arena.nodes@, roots@),
        exists|d: Map<u64, nat>| #[trigger] forest(arena.nodes@, d),
    ensures r == adjacent(arena.nodes@, roots@, left, right),
))]
pub(super) fn are_adjacent<K>(
    arena: &Store<Node<K>>, roots: &[NodeId], left: NodeId, right: NodeId,
) -> bool {
    let parent = arena.get(left).expect("live left paragraph").parent;
    if parent != arena.get(right).expect("live right paragraph").parent {
        return false;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        let d = choose|d: Map<u64, nat>| #[trigger] forest(arena.nodes@, d);
        sibling_membership(arena.nodes@, roots@, d, parent, left);
        sibling_membership(arena.nodes@, roots@, d, parent, right);
    }
    arena.index_of(roots, right) == arena.index_of(roots, left) + 1
}

#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        old(arena).indexed(), exists|d: Map<u64, nat>| #[trigger] forest(old(arena).nodes@, d),
        roots_match(old(arena).nodes@, old(roots)@),
        old(arena).nodes@.contains_key(left.0), old(arena).nodes@.contains_key(right.0),
        adjacent(old(arena).nodes@, old(roots)@, left, right),
    ensures
        final(changes)@ == old(changes)@.push(Change::Join { left, right, offset }),
        final(arena).indexed(), roots_match(final(arena).nodes@, final(roots)@),
        exists|rank: Map<u64, nat>| #[trigger] forest(final(arena).nodes@, rank),
        final(arena).nodes@.dom() == old(arena).nodes@.dom().remove(right.0),
        children(final(arena).nodes@, left.0) ==
            children(old(arena).nodes@, left.0) + children(old(arena).nodes@, right.0),
        final(arena).next_id == old(arena).next_id,
))]
pub(super) fn join_paragraphs<K>(
    arena: &mut Store<Node<K>>,
    roots: &mut Vec<NodeId>,
    left: NodeId,
    right: NodeId,
    offset: usize,
    changes: &mut Vec<Change>,
) {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost m = arena.nodes@;
        let ghost d = choose|d: Map<u64, nat>| #[trigger] forest(m, d);
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        sibling_destination(m, d, right, left, 0);
        assert forall|c: NodeId| #[trigger] m[right.0].children@.contains(c)
            implies m.contains_key(c.0) by { assert(edge(m, right.0, c, d)); }
    }
    arena.move_suffix(right, 0, left);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost n = arena.nodes@;
        let ghost rank = tail_rank(m, d, children(m, right.0).skip(0), left);
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        transfer_preserves(m, n, right, 0, left, d, roots@);
        assert(children(m, right.0).skip(0) =~= children(m, right.0));
        assert(edge(m, right.0, left, d));
        assert(edge(m, right.0, right, d));
        assert(n[right.0].parent == m[right.0].parent);
        assert(n[left.0].parent == m[left.0].parent);
        assert(children(n, right.0).len() == 0);
        assert(children(n, left.0) == children(m, left.0) + children(m, right.0));
    }
    let removed = prune::remove_subtree(arena, roots, right);
    assert!(removed, "live right paragraph");
    #[cfg(verus_keep_ghost)]
    proof! {
        let result = arena.nodes@;
        assert forall|k: u64| n.contains_key(k) && k != right.0 implies result.contains_key(k) by {
            if !result.contains_key(k) {
                exact_cut(n, result, rank, right, NodeId(k), rank[k]);
                leaf_has_no_descendants(n, rank, right, NodeId(k), rank[k]);
            }
        }
        assert(result.dom() =~= m.dom().remove(right.0));
        if n[right.0].parent == Some(left) { assert(edge(n, left.0, left, rank)); }
        assert(result[left.0] == n[left.0]);
    }
    changes.push(Change::Join { left, right, offset });
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == (text@.len() == 0),
))]
pub(super) fn empty_text(text: &str) -> bool {
    text.is_empty()
}

#[cfg_attr(verus_keep_ghost, verus_spec(
    ensures
        final(left)@ == old(left)@ + right@,
        final(left)@.len() == old(left)@.len() + right@.len(),
))]
pub(super) fn append_text(left: &mut String, right: &str) {
    left.push_str(right);
}
