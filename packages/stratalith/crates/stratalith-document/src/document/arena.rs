use super::DocumentError;
use crate::Node;
use std::collections::HashMap;

/// Identifies a node within its document, including when undo restores it.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct NodeId(u64);

#[derive(Clone, Default)]
pub(super) struct NodeArena {
    nodes: HashMap<NodeId, Node>,
    next_id: u64,
}

impl NodeArena {
    pub(super) fn previously_issued(&self, id: NodeId) -> bool {
        id.0 < self.next_id
    }

    fn issue_next_id(&mut self) -> Result<NodeId, DocumentError> {
        let id = NodeId(self.next_id);
        self.next_id = self
            .next_id
            .checked_add(1)
            .ok_or(DocumentError::NodeIdExhausted)?;
        Ok(id)
    }

    pub(super) fn insert_with_new_id(
        &mut self,
        create: impl FnOnce(NodeId) -> Node,
    ) -> Result<NodeId, DocumentError> {
        let id = self.issue_next_id()?;
        self.nodes.insert(id, create(id));
        Ok(id)
    }

    pub(super) fn unissued_ids(&self) -> impl Iterator<Item = NodeId> + use<> {
        (self.next_id..u64::MAX).map(NodeId)
    }

    pub(super) fn insert_with_supplied_id(&mut self, node: Node) -> Result<(), DocumentError> {
        let id = node.id();
        if id.0 == u64::MAX || id.0 > self.next_id || self.nodes.contains_key(&id) {
            return Err(DocumentError::NodeUnavailable(id));
        }
        if id.0 == self.next_id {
            self.issue_next_id()?;
        }
        self.nodes.insert(id, node);
        Ok(())
    }

    pub(super) fn get(&self, id: NodeId) -> Option<&Node> {
        self.nodes.get(&id)
    }

    pub(super) fn get_mut(&mut self, id: NodeId) -> Option<&mut Node> {
        self.nodes.get_mut(&id)
    }

    pub(super) fn remove(&mut self, id: NodeId) -> Option<Node> {
        self.nodes.remove(&id)
    }

    #[cfg(test)]
    pub(super) fn len(&self) -> usize {
        self.nodes.len()
    }

    #[cfg(test)]
    pub(super) fn is_empty(&self) -> bool {
        self.nodes.is_empty()
    }

    #[cfg(test)]
    pub(super) fn capacity(&self) -> usize {
        self.nodes.capacity()
    }
}

#[cfg(test)]
mod tests {
    use super::{NodeArena, NodeId};
    use crate::kind;
    use crate::{Node, NodeKind};

    fn node(id: NodeId) -> Node {
        Node {
            id,
            parent: None,
            kind: NodeKind::from(kind::Paragraph),
            children: Vec::new(),
        }
    }

    #[test]
    fn exhausted_ids_roll_back_partial_list_creation_and_allow_retry() {
        use crate::builder::{document, paragraph, text};
        use crate::{
            Affinity, BlockSpan, Edit, ListKind, ListTarget, TextBlockPosition, Transaction,
        };

        let mut doc = document([paragraph([text("a")])]).unwrap();
        let block = doc.blocks()[0];
        let at = TextBlockPosition {
            block,
            offset: 1,
            affinity: Affinity::Downstream,
        };
        // A new list needs both a list and an item. Only one ID remains.
        doc.arena.next_id = u64::MAX - 1;
        let before = doc.clone();
        let mut selection = BlockSpan::caret(at);
        let tx = || {
            Transaction::new([
                Edit::InsertText {
                    at,
                    text: "!".into(),
                },
                Edit::WrapInList {
                    block,
                    list: ListTarget::New(ListKind::Bullet),
                },
            ])
        };
        assert!(tx().stage(&doc).is_err());
        assert!(tx().apply(&mut doc, Some(&mut selection)).is_err());
        assert_eq!(doc, before);
        assert_eq!(selection, BlockSpan::caret(at));
        assert_eq!(doc.unissued_node_ids().next(), Some(NodeId(u64::MAX - 1)));

        Transaction::new([Edit::WrapInQuote(block)])
            .apply(&mut doc, None)
            .unwrap();
        assert_eq!(doc.unissued_node_ids().next(), None);
        assert!(
            Transaction::new([Edit::WrapInQuote(block)])
                .apply(&mut doc, None)
                .is_err()
        );
        Transaction::new([Edit::InsertText {
            at,
            text: "!".into(),
        }])
        .apply(&mut doc, None)
        .unwrap();
        assert_eq!(doc.text_content(block).as_deref(), Some("a!"));
    }

    #[test]
    fn stale_key_cannot_mutate_or_remove_replacement() {
        let mut arena = NodeArena::default();
        let old = arena.insert_with_new_id(node).unwrap();
        arena.remove(old).unwrap();
        let new = arena.insert_with_new_id(node).unwrap();

        let stale_mutation = arena.get_mut(old).is_some();
        let stale_removal = arena.remove(old);

        assert!(!stale_mutation);
        assert!(stale_removal.is_none());
        assert_eq!(arena.get(new).unwrap().id(), new);
        assert_eq!(arena.len(), 1);
    }

    #[test]
    fn live_key_allows_mutation() {
        let mut arena = NodeArena::default();
        let id = arena.insert_with_new_id(node).unwrap();

        arena.get_mut(id).unwrap().kind = NodeKind::from(kind::Heading {
            level: crate::HeadingLevel::H2,
        });

        assert_eq!(
            arena.get(id).unwrap().kind(),
            &NodeKind::Heading(kind::Heading {
                level: crate::HeadingLevel::H2
            })
        );
    }

    #[test]
    fn unknown_index_is_rejected() {
        let mut arena = NodeArena::default();
        let id = NodeId(u64::MAX);

        let found = arena.get(id).is_some();
        let mutable = arena.get_mut(id).is_some();
        let removed = arena.remove(id);

        assert!(!found);
        assert!(!mutable);
        assert!(removed.is_none());
        assert!(arena.is_empty());
    }

    #[test]
    fn removal_invalidates_key() {
        let mut arena = NodeArena::default();
        let id = arena.insert_with_new_id(node).unwrap();

        let removed = arena.remove(id).unwrap();

        assert_eq!(removed.id(), id);
        assert!(arena.get(id).is_none());
        assert!(arena.get_mut(id).is_none());
        assert!(arena.remove(id).is_none());
        assert!(arena.is_empty());
    }
}
