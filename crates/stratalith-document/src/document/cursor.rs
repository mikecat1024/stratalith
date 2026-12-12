use super::{id::NodeId, node::Node, store::Store, walk::{self, WalkStep}};
use crate::kind::{CursorKind, NodeKind, classify_cursor};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// A node visited by [`crate::TextBlock::cursor_walk`].
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
pub struct CursorNode<'doc> {
    pub(super) id: NodeId,
    pub(super) kind: CursorKind<'doc>,
}

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
pub(super) enum Walk<'doc> {
    EnterContainer(NodeId),
    Node(CursorNode<'doc>),
}

#[cfg(verus_keep_ghost)]
verus! {
pub(super) open spec fn atomic(kind: NodeKind) -> bool {
    match kind {
        NodeKind::Text(_) | NodeKind::Code(_) | NodeKind::CodeBlock(_)
        | NodeKind::SoftBreak(_) | NodeKind::HardBreak(_) | NodeKind::InlineHtml(_)
        | NodeKind::Image(_) => true,
        _ => false,
    }
}

pub(super) open spec fn node_width(kind: NodeKind) -> nat {
    match kind {
        NodeKind::Text(t) => t.0@.len(),
        NodeKind::Code(c) => c.0@.len(),
        NodeKind::CodeBlock(b) => b.code@.len(),
        _ => if atomic(kind) { 1 } else { 0 },
    }
}

pub(super) open spec fn width(visit: Walk) -> nat {
    match visit {
        Walk::EnterContainer(_) => 0,
        Walk::Node(node) => crate::kind::units(node.kind),
    }
}

pub(super) open spec fn identity(visit: Walk) -> NodeId {
    match visit {
        Walk::EnterContainer(id) => id,
        Walk::Node(node) => node.id,
    }
}
}

// A text node inside an image also qualifies. The walk skips that subtree.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.is_some() == atomic(node.kind), r.is_some() ==> r.unwrap().id == node.id,
        r.is_some() ==> crate::kind::units(r.unwrap().kind) == node_width(node.kind),
))]
pub(super) fn from_node<'doc>(node: &'doc Node<NodeKind>) -> Option<CursorNode<'doc>> {
    match classify_cursor(&node.kind) {
        Ok(kind) => Some(CursorNode { id: node.id, kind }),
        Err(_) => None,
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures match r {
        WalkStep::Descend(item) => !atomic(node.kind) && item == Walk::EnterContainer(node.id),
        WalkStep::SkipChildren(item) => atomic(node.kind) && identity(item) == node.id
            && item is Node && width(item) == node_width(node.kind),
    },
))]
pub(super) fn step<'doc>(node: &'doc Node<NodeKind>) -> WalkStep<Walk<'doc>> {
    match from_node(node) {
        Some(cursor) => WalkStep::SkipChildren(Walk::Node(cursor)),
        None => WalkStep::Descend(Walk::EnterContainer(node.id)),
    }
}

impl Walk<'_> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == identity(*self)))]
    pub(super) fn id(&self) -> NodeId {
        match self {
            Self::EnterContainer(id) => *id,
            Self::Node(node) => node.id,
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.0 == identity(visit), r.1 == width(visit),
))]
pub(super) fn measure(visit: Walk<'_>) -> (NodeId, usize) {
    let len = match &visit {
        Walk::Node(node) => crate::kind::measure(&node.kind),
        Walk::EnterContainer(_) => 0,
    };
    (visit.id(), len)
}

#[cfg(verus_keep_ghost)]
use crate::{forest::forest, traversal::{advance, extend, follows, top_live}};

#[cfg(verus_keep_ghost)]
verus! {
pub(super) open spec fn pending_width(
    m: Map<u64, Node<NodeKind>>, stack: Seq<NodeId>, fuel: nat,
) -> nat
    decreases fuel,
{
    if stack.len() == 0 || fuel == 0 { 0 }
    else {
        let kind = m[stack.last().0].kind;
        node_width(kind) + pending_width(m, advance(m, stack, !atomic(kind)), (fuel - 1) as nat)
    }
}

pub(super) open spec fn visited_width(m: Map<u64, Node<NodeKind>>, seen: Seq<NodeId>) -> nat
    decreases seen.len(),
{
    if seen.len() == 0 { 0 }
    else { visited_width(m, seen.drop_last()) + node_width(m[seen.last().0].kind) }
}

pub(super) open spec fn finished(
    m: Map<u64, Node<NodeKind>>, root: NodeId, total: usize,
    seen: Seq<NodeId>, stacks: Seq<Seq<NodeId>>, choices: Seq<bool>,
) -> bool {
    &&& follows(m, root, seen, stacks, choices)
    &&& stacks.last().len() == 0
    &&& seen.no_duplicates()
    &&& seen.len() > 0 && seen[0] == root
    &&& forall|x: NodeId| #[trigger] seen.contains(x) == (x == root ||
        exists|i: int| 0 <= i < seen.len() && #[trigger] choices[i]
            && crate::forest::children(m, seen[i].0).contains(x))
    &&& seen.len() <= m.dom().len()
    &&& total == visited_width(m, seen)
    &&& forall|i: int| 0 <= i < seen.len() ==>
        #[trigger] choices[i] == !atomic(m[seen[i].0].kind)
}

pub(super) open spec fn subtree_width(m: Map<u64, Node<NodeKind>>, root: NodeId) -> nat {
    pending_width(m, seq![root], m.dom().len())
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        arena.indexed(), arena.nodes@.contains_key(root.0),
        exists|d: Map<u64, nat>| #[trigger] forest(arena.nodes@, d),
        subtree_width(arena.nodes@, root) <= usize::MAX,
    ensures
        r == subtree_width(arena.nodes@, root),
        exists|seen: Seq<NodeId>, stacks: Seq<Seq<NodeId>>, choices: Seq<bool>|
            #[trigger] finished(arena.nodes@, root, r, seen, stacks, choices),
))]
pub(super) fn length(arena: &Store<Node<NodeKind>>, root: NodeId) -> usize {
    let mut stack = Vec::new();
    stack.push(root);
    let mut total = 0usize;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost m = arena.nodes@;
        let ghost d = choose|d: Map<u64, nat>| #[trigger] forest(m, d);
        let ghost mut seen = Seq::<NodeId>::empty();
        let ghost mut stacks = seq![stack@];
        let ghost mut choices = Seq::<bool>::empty();
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            arena.indexed(), arena.nodes@ == m, m.contains_key(root.0), forest(m, d),
            follows(m, root, seen, stacks, choices), stacks.last() == stack@,
            subtree_width(m, root) <= usize::MAX,
            total == visited_width(m, seen),
            forall|i: int| 0 <= i < seen.len() ==>
                #[trigger] choices[i] == !atomic(m[seen[i].0].kind),
            total + pending_width(m, stack@, (m.dom().len() - seen.len()) as nat)
                == subtree_width(m, root),
        decreases m.dom().len() - seen.len(),
    ))]
    while !stack.is_empty() {
        #[cfg(verus_keep_ghost)]
        proof! { top_live(m, d, root, seen, stacks, choices); }
        let item = walk::next(arena, &mut stack, &step).expect("nonempty cursor stack");
        let (_, len) = measure(item);
        #[cfg(verus_keep_ghost)]
        proof! {
            let id = stacks.last().last();
            let expand = !atomic(m[id.0].kind);
            assert(stack@ == advance(m, stacks.last(), expand));
            assert(len == node_width(m[id.0].kind));
            extend(m, root, seen, stacks, choices, stack@, expand);
            assert(seen.push(id).drop_last() =~= seen);
            assert forall|i: int| 0 <= i < seen.push(id).len() implies
                #[trigger] choices.push(expand)[i] == !atomic(m[seen.push(id)[i].0].kind) by {
                if i < seen.len() { assert(choices.push(expand)[i] == choices[i]); }
            }
            seen = seen.push(id);
            stacks = stacks.push(stack@);
            choices = choices.push(expand);
        }
        total += len;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        crate::traversal::coverage(m, d, root, seen, stacks, choices);
        crate::traversal::remaining_bound(m, d, root, seen, stacks, choices);
        assert(finished(m, root, total, seen, stacks, choices));
    }
    total
}
