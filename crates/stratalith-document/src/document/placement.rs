use super::{Document, NodeId};
use crate::NodeKind;
#[cfg(verus_keep_ghost)]
use crate::{forest::{edge, forest}, kind::{block_kind, accepts_child, children_of}, node::Node};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DocumentError {
    InvalidIndex { index: usize, len: usize },
    NodeNotFound(NodeId),
    NoMatchingAncestor(NodeId),
    CannotHaveChildren(NodeId),
    InvalidChild { parent: NodeId },
    ListItemNeedsList,
    ExpectedRootBlock,
    NodeUnavailable(NodeId),
    NodeIdExhausted,
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == if index <= len { Ok(()) } else { Err(DocumentError::InvalidIndex { index, len }) },
))]
pub(super) fn validate_insertion_index(index: usize, len: usize) -> Result<(), DocumentError> {
    if index > len {
        return Err(DocumentError::InvalidIndex { index, len });
    }
    Ok(())
}

#[cfg(verus_keep_ghost)]
verus! {
pub(super) open spec fn inside_link(
    m: Map<u64, Node<NodeKind>>, d: Map<u64, nat>, id: NodeId,
) -> bool
    decreases d[id.0],
{
    let kind = m[id.0].kind;
    if kind is Link { true }
    else if block_kind(kind) || kind is Image { false }
    else {
        match m[id.0].parent {
            Some(p) if d[p.0] < d[id.0] => inside_link(m, d, p),
            _ => false,
        }
    }
}

pub(super) open spec fn placement(
    doc: Document, d: Map<u64, nat>, parent: Option<NodeId>, index: usize, kind: NodeKind,
) -> Result<(), DocumentError> {
    let len = match parent {
        None => doc.blocks@.len(),
        Some(p) => doc.arena.nodes@[p.0].children@.len(),
    };
    let checked = if index <= len { Ok(()) }
        else { Err(DocumentError::InvalidIndex { index, len: len as usize }) };
    match parent {
        None => {
            if !block_kind(kind) { Err(DocumentError::ExpectedRootBlock) }
            else if kind is ListItem { Err(DocumentError::ListItemNeedsList) }
            else { checked }
        },
        Some(p) => {
            let m = doc.arena.nodes@;
            if !m.contains_key(p.0) { Err(DocumentError::NodeNotFound(p)) }
            else if children_of(m[p.0].kind).is_none() { Err(DocumentError::CannotHaveChildren(p)) }
            else if !accepts_child(m[p.0].kind, kind) || (kind is Link && inside_link(m, d, p)) {
                Err(DocumentError::InvalidChild { parent: p })
            } else { checked }
        },
    }
}
}

impl Document {
    // An image description starts a fresh link context, even inside a link.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.arena.indexed(), self.arena.nodes@.contains_key(start.0),
            exists|d: Map<u64, nat>| #[trigger] forest(self.arena.nodes@, d),
        ensures forall|d: Map<u64, nat>| #[trigger] forest(self.arena.nodes@, d) ==>
            r == inside_link(self.arena.nodes@, d, start),
    ))]
    fn inside_link(&self, start: NodeId) -> bool {
        let mut id = start;
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost m = self.arena.nodes@;
            let ghost rank = choose|d: Map<u64, nat>| #[trigger] forest(m, d);
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                self.arena.indexed(), self.arena.nodes@ == m, forest(m, rank), m.contains_key(id.0),
                forall|d: Map<u64, nat>| #[trigger] forest(m, d) ==>
                    inside_link(m, d, start) == inside_link(m, d, id),
            decreases rank[id.0],
        ))]
        loop {
            let node = self.arena.get(id).expect("ancestor is live");
            if matches!(&node.kind, NodeKind::Link(_)) {
                return true;
            }
            if node.kind.is_block() || matches!(&node.kind, NodeKind::Image(_)) {
                return false;
            }
            let Some(parent) = node.parent else { return false };
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(edge(m, parent.0, id, rank));
                assert forall|d: Map<u64, nat>| #[trigger] forest(m, d) implies
                    inside_link(m, d, start) == inside_link(m, d, parent) by {
                    assert(edge(m, parent.0, id, d));
                }
            }
            id = parent;
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.arena.indexed(),
            exists|d: Map<u64, nat>| #[trigger] forest(self.arena.nodes@, d),
        ensures
            forall|d: Map<u64, nat>| #[trigger] forest(self.arena.nodes@, d) ==>
                r == placement(*self, d, parent, index, *kind),
            r.is_ok() ==> match parent {
                None => index <= self.blocks@.len(),
                Some(p) => self.arena.nodes@.contains_key(p.0)
                    && index <= self.arena.nodes@[p.0].children@.len(),
            },
    ))]
    pub(super) fn validate_node_placement(
        &self,
        parent: Option<NodeId>,
        index: usize,
        kind: &NodeKind,
    ) -> Result<(), DocumentError> {
        let Some(parent) = parent else {
            if kind.is_top_level() {
                return validate_insertion_index(index, self.blocks.len());
            }
            return Err(if kind.is_block() {
                DocumentError::ListItemNeedsList
            } else {
                DocumentError::ExpectedRootBlock
            });
        };
        let Some(node) = self.arena.get(parent) else {
            return Err(DocumentError::NodeNotFound(parent));
        };
        if !node.kind.can_have_children() {
            return Err(DocumentError::CannotHaveChildren(parent));
        }
        if !node.kind.accepts(kind)
            || (matches!(kind, NodeKind::Link(_)) && self.inside_link(parent))
        {
            return Err(DocumentError::InvalidChild { parent });
        }
        validate_insertion_index(index, node.children.len())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Change, kind};

    #[test]
    fn placement_errors_precede_exhaustion_and_leave_the_log_untouched() {
        let mut doc = Document::new();
        doc.arena.next_id = u64::MAX;
        let id = NodeId(u64::MAX);
        let mut changes = vec![Change::RemoveBlock { block: NodeId(1), into: None }];
        for (parent, index, expected) in [
            (Some(id), 0, DocumentError::NodeNotFound(id)),
            (None, 1, DocumentError::InvalidIndex { index: 1, len: 0 }),
            (None, 0, DocumentError::NodeUnavailable(id)),
        ] {
            let result = doc.insert_with_changes(id, parent, index, kind::Paragraph.into(), &mut changes);
            assert_eq!(result, Err(expected));
            assert!(doc.blocks.is_empty());
            assert!(doc.arena.nodes.is_empty());
            assert_eq!(doc.arena.next_id, u64::MAX);
            assert!(matches!(changes.as_slice(), [Change::RemoveBlock { block: NodeId(1), into: None }]));
        }
    }
}
