use crate::{
    NodeId, NodeKind, cursor::{atomic, lookup, node_width, pending_offset}, node::Node,
    traversal::advance,
};
use vstd::prelude::*;

verus! {
pub(crate) type Tree = Map<u64, Node<NodeKind>>;

// For each unvisited target, restarting from the block gives the same
// offset as continuing from the current stack and accumulated width.
pub(crate) open spec fn remaining(
    m: Tree, root: NodeId, seen: Seq<NodeId>, pending: Seq<NodeId>, base: nat,
) -> bool {
    forall|x: NodeId| !seen.contains(x) ==> #[trigger] lookup(m, root, Some(x))
        == pending_offset(m, pending, (m.dom().len() - seen.len()) as nat, Some(x), base)
}

pub(crate) proof fn start(m: Tree, root: NodeId)
    ensures remaining(m, root, seq![], seq![root], 0),
{}

pub(crate) proof fn step(
    m: Tree, root: NodeId, seen: Seq<NodeId>, pending: Seq<NodeId>, base: nat,
)
    requires
        remaining(m, root, seen, pending, base),
        pending.len() > 0, seen.len() < m.dom().len(), !seen.contains(pending.last()),
    ensures
        lookup(m, root, Some(pending.last())) == Some(base),
        remaining(m, root, seen.push(pending.last()),
            advance(m, pending, !atomic(m[pending.last().0].kind)),
            base + node_width(m[pending.last().0].kind)),
{
    let id = pending.last();
    let fuel = (m.dom().len() - seen.len()) as nat;
    let kind = m[id.0].kind;
    let next = advance(m, pending, !atomic(kind));
    assert(pending_offset(m, pending, fuel, Some(id), base) == Some(base));
    assert forall|x: NodeId| !seen.push(id).contains(x) implies #[trigger] lookup(m, root, Some(x))
        == pending_offset(m, next, (fuel - 1) as nat, Some(x), base + node_width(kind)) by {
        if x == id {
            assert(seen.push(id)[seen.len() as int] == x);
        }
        if seen.contains(x) {
            let i = seen.index_of(x);
            assert(seen.push(id)[i] == x);
            assert(seen.push(id).contains(x));
        }
        assert(lookup(m, root, Some(x)) == pending_offset(m, pending, fuel, Some(x), base));
    }
}

pub(crate) proof fn origin(m: Tree, root: NodeId)
    requires m.contains_key(root.0),
    ensures lookup(m, root, Some(root)) == Some(0nat),
{
    assert(m.dom().len() > 0);
}
}
