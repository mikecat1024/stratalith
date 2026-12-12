use super::{id::NodeId, node::Node, walk::WalkStep};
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
