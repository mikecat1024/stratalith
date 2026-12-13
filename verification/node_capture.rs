use crate::{
    Edit, NodeId, NodeKind, cursor::subtree_width, forest::{children, edge, forest, subtree_cut},
    mutation::{changed, ready}, node::Node, placement_invariant::{allowed, valid},
    removals::{Pending, block_root, captured, live_block, subtree_saved},
    structural_width::cost, traversal::follows, tree::Staged,
};
use vstd::prelude::*;

verus! {
type Tree = Map<u64, Node<NodeKind>>;
type Rank = Map<u64, nat>;

// The snapshot walk follows the original child links. The cut is specified
// by missing parents in the remaining forest. Compare them up the parent path.
proof fn visited(
    m: Tree, n: Tree, d: Rank, root: NodeId, id: NodeId, seen: Seq<NodeId>, choices: Seq<bool>,
)
    requires
        forest(m, d), subtree_cut(m, n, root), m.contains_key(id.0),
        forall|i: int| 0 <= i < seen.len() ==> #[trigger] choices[i],
        forall|x: NodeId| #[trigger] seen.contains(x) == (x == root ||
            exists|i: int| 0 <= i < seen.len() && #[trigger] choices[i]
                && children(m, seen[i].0).contains(x)),
    ensures seen.contains(id) == !n.contains_key(id.0),
    decreases d[id.0],
{
    if id != root {
        if seen.contains(id) {
            let i = choose|i: int| 0 <= i < seen.len() && #[trigger] choices[i]
                && children(m, seen[i].0).contains(id);
            assert(edge(m, seen[i].0, id, d));
            assert(seen.contains(seen[i]));
        }
        if let Some(p) = m[id.0].parent {
            assert(edge(m, p.0, id, d));
            visited(m, n, d, root, p, seen, choices);
            if seen.contains(p) {
                let i = seen.index_of(p);
                assert(choices[i] && children(m, seen[i].0).contains(id));
                assert(seen.contains(id));
            }
        }
    }
}

// An inline cut cannot remove a text block. Every ancestor of a block
// must itself accept block children.
proof fn removed_block(m: Tree, n: Tree, d: Rank, root: NodeId, id: NodeId)
    requires
        forest(m, d), valid(m), subtree_cut(m, n, root),
        block_root(m, id), !n.contains_key(id.0),
    ensures block_root(m, root),
    decreases d[id.0],
{
    if id != root {
        let p = m[id.0].parent.unwrap();
        assert(edge(m, p.0, id, d));
        assert(allowed(m, d, Some(p), m[id.0].kind));
        assert(block_root(m, p));
        removed_block(m, n, d, root, p);
    }
}

proof fn snapshots(
    m: Tree, n: Tree, d: Rank, root: NodeId, a: Pending, b: Pending, index: usize,
) -> (seen: Seq<NodeId>)
    requires forest(m, d), subtree_cut(m, n, root), subtree_saved(m, root, a, b, index),
    ensures
        captured(m, a, b, seen, index),
        forall|id: NodeId| m.contains_key(id.0) ==> #[trigger] seen.contains(id) == !n.contains_key(id.0),
{
    let (seen, stacks, choices) = choose|seen: Seq<NodeId>, stacks: Seq<Seq<NodeId>>, choices: Seq<bool>| {
        &&& #[trigger] follows(m, root, seen, stacks, choices)
        &&& stacks.last().len() == 0 && seen.no_duplicates()
        &&& forall|i: int| 0 <= i < seen.len() ==> #[trigger] choices[i]
        &&& forall|x: NodeId| #[trigger] seen.contains(x) == (x == root ||
            exists|i: int| 0 <= i < seen.len() && #[trigger] choices[i]
                && children(m, seen[i].0).contains(x))
        &&& captured(m, a, b, seen, index)
    };
    assert forall|id: NodeId| m.contains_key(id.0) implies
        #[trigger] seen.contains(id) == !n.contains_key(id.0) by {
        visited(m, n, d, root, id, seen, choices);
    }
    seen
}

pub(crate) proof fn advance(a: Staged, b: Staged, e: Edit, id: NodeId)
    requires
        changed(a, b, e), ready(a, cost(e)), live_block(a.document.arena.nodes@, id),
        !a.removed_blocks.starts@.contains_key(id.0),
    ensures
        b.removed_blocks.starts@.contains_key(id.0) == !live_block(b.document.arena.nodes@, id),
        b.removed_blocks.starts@.contains_key(id.0) ==> {
            &&& b.removed_blocks.starts@[id.0] == a.changes@.len()
            &&& forall|i: int| 0 <= i < b.removed_blocks.snapshots@.len()
                && #[trigger] b.removed_blocks.snapshots@[i].0 == id ==>
                b.removed_blocks.snapshots@[i].1@.len() == subtree_width(a.document.arena.nodes@, id)
        },
{
    let m = a.document.arena.nodes@;
    let n = b.document.arena.nodes@;
    let prior = a.removed_blocks;
    let after = b.removed_blocks;
    assert(a.changes.len() == a.changes@.len());
    assert(a.changes@.len() <= usize::MAX);
    if let Edit::RemoveNode(root) = e {
        let d = choose|d: Rank| #[trigger] forest(m, d);
        if n.contains_key(id.0) {
            assert(n[id.0].kind == m[id.0].kind);
        } else {
            removed_block(m, n, d, root, id);
        }
        if block_root(m, root) {
            let seen = snapshots(m, n, d, root, prior, after, a.changes@.len() as usize);
            assert(after.starts@.contains_key(id.0) == seen.contains(id));
            assert(after.starts@.contains_key(id.0) ==> after.starts@[id.0] == a.changes@.len());
            assert forall|i: int| 0 <= i < after.snapshots@.len()
                && #[trigger] after.snapshots@[i].0 == id implies
                after.snapshots@[i].1@.len() == subtree_width(m, id) by {
                if i < prior.snapshots@.len() {
                    assert(prior.snapshots@[i].0.0 == id.0);
                    assert(prior.starts@.contains_key(id.0));
                }
            }
        }
    } else if let Edit::ReplaceNodeText { node, .. } = e {
        let delta = b.changes@.skip(a.changes@.len() as int);
        assert(crate::trace::write_result(a.document, b.document, e, Some(delta)));
        if node == id {
            assert(m[id.0].kind is CodeBlock);
            assert(n[id.0].kind is CodeBlock);
        } else {
            assert(n[id.0] == m[id.0]);
        }
        assert(live_block(n, id));
    } else {
        assert(n.contains_key(id.0) && n[id.0].kind == m[id.0].kind);
    }
}

pub(crate) proof fn keep(a: Staged, b: Staged, e: Edit, id: NodeId)
    requires changed(a, b, e), ready(a, cost(e)), a.removed_blocks.starts@.contains_key(id.0),
    ensures
        b.removed_blocks.starts@.contains_key(id.0),
        b.removed_blocks.starts@[id.0] == a.removed_blocks.starts@[id.0],
        forall|i: int| 0 <= i < a.removed_blocks.snapshots@.len() ==>
            i < b.removed_blocks.snapshots@.len()
            && #[trigger] b.removed_blocks.snapshots@[i] == a.removed_blocks.snapshots@[i],
{
    let m = a.document.arena.nodes@;
    if let Edit::RemoveNode(root) = e {
        if block_root(m, root) {
            let d = choose|d: Rank| #[trigger] forest(m, d);
            snapshots(m, b.document.arena.nodes@, d, root,
                a.removed_blocks, b.removed_blocks, a.changes@.len() as usize);
            assert(b.removed_blocks.starts@.contains_key(id.0));
        }
    } else {
        assert(b.removed_blocks == a.removed_blocks);
    }
}
}
