use super::{id::NodeId, node::Node, store::Store};
use crate::NodeKind;
#[cfg(verus_keep_ghost)]
use crate::{cursor::atomic, forest::{edge, forest}};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {
pub(super) open spec fn is_block(kind: NodeKind) -> bool {
    matches!(kind, NodeKind::Paragraph(_) | NodeKind::Heading(_) | NodeKind::CodeBlock(_))
}

pub(super) open spec fn nearest(
    m: Map<u64, Node<NodeKind>>, d: Map<u64, nat>, id: NodeId,
) -> Option<NodeId>
    decreases d[id.0],
{
    if is_block(m[id.0].kind) { Some(id) }
    else {
        match m[id.0].parent {
            Some(p) if d[p.0] < d[id.0] => nearest(m, d, p),
            _ => None,
        }
    }
}

pub(super) open spec fn exposed(
    m: Map<u64, Node<NodeKind>>, d: Map<u64, nat>, id: NodeId,
) -> bool
    decreases d[id.0],
{
    if is_block(m[id.0].kind) { true }
    else {
        match m[id.0].parent {
            Some(p) if d[p.0] < d[id.0] => !atomic(m[p.0].kind) && exposed(m, d, p),
            _ => false,
        }
    }
}

proof fn path_bound(
    m: Map<u64, Node<NodeKind>>, rank: Map<u64, nat>, seen: Seq<NodeId>, current: NodeId,
)
    requires
        m.contains_key(current.0), seen.no_duplicates(),
        forall|i: int| 0 <= i < seen.len() ==> m.contains_key(#[trigger] seen[i].0)
            && rank[seen[i].0] > rank[current.0],
    ensures seen.len() < m.dom().len(), seen.push(current).no_duplicates(),
{
    if seen.contains(current) { assert(seen[seen.index_of(current)] == current); }
    let nodes = seen.push(current);
    assert(nodes.no_duplicates());
    let keys = crate::trace::keys(nodes);
    assert forall|k: u64| #[trigger] keys.to_set().contains(k) implies m.contains_key(k) by {
        keys.to_set_ensures();
        let i = keys.index_of(k);
        assert(nodes[i].0 == k);
        if i < seen.len() { assert(nodes[i] == seen[i]); }
        else { assert(nodes[i] == current); }
    }
    crate::trace::live_bound(nodes, m.dom());
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        arena.indexed(), arena.nodes@.contains_key(start.id.0),
        arena.nodes@[start.id.0] == *start,
        exists|d: Map<u64, nat>| #[trigger] forest(arena.nodes@, d),
    ensures
        forall|d: Map<u64, nat>| #[trigger] forest(arena.nodes@, d)
            ==> r == nearest(arena.nodes@, d, start.id),
        r.is_some() ==> arena.nodes@.contains_key(r.unwrap().0)
            && is_block(arena.nodes@[r.unwrap().0].kind),
))]
pub(super) fn nearest_block<'a>(
    arena: &'a Store<Node<NodeKind>>,
    start: &'a Node<NodeKind>,
) -> Option<NodeId> {
    let mut node = start;
    let mut remaining = arena.len();
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost m = arena.nodes@;
        let ghost mut seen = Seq::<NodeId>::empty();
        let ghost rank = choose|d: Map<u64, nat>| #[trigger] forest(m, d);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            arena.indexed(), arena.nodes@ == m, forest(m, rank),
            m.contains_key(node.id.0), m[node.id.0] == *node,
            seen.len() + remaining == m.dom().len(), seen.no_duplicates(),
            forall|i: int| 0 <= i < seen.len() ==> m.contains_key(#[trigger] seen[i].0)
                && rank[seen[i].0] > rank[node.id.0],
            forall|d: Map<u64, nat>| #[trigger] forest(m, d) ==>
                nearest(m, d, start.id) == nearest(m, d, node.id),
        decreases remaining,
    ))]
    while !node.kind.is_text_block() {
        #[cfg(verus_keep_ghost)]
        proof! { path_bound(m, rank, seen, node.id); }
        if remaining == 0 {
            return None;
        }
        remaining -= 1;
        let parent = node.parent?;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(edge(m, parent.0, node.id, rank));
            assert forall|i: int| 0 <= i < seen.push(node.id).len() implies
                m.contains_key(#[trigger] seen.push(node.id)[i].0)
                && rank[seen.push(node.id)[i].0] > rank[parent.0] by {
                if i < seen.len() { assert(seen.push(node.id)[i] == seen[i]); }
            }
            seen = seen.push(node.id);
            assert forall|d: Map<u64, nat>| #[trigger] forest(m, d) implies
                nearest(m, d, start.id) == nearest(m, d, parent) by {
                assert(edge(m, parent.0, node.id, d));
            }
        }
        node = arena.get(parent)?;
    }
    Some(node.id)
}
