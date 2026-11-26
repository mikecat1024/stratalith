use crate::Node;
use std::collections::HashMap;
use std::collections::hash_map::Entry;

/// Identifies a node within its document, including when undo restores it.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct NodeId(u64);

#[derive(Clone, Default)]
pub(super) struct NodeArena {
    nodes: HashMap<NodeId, Node>,
    next_id: u64,
}

impl NodeArena {
    pub(super) fn insert_with_key(&mut self, create: impl FnOnce(NodeId) -> Node) -> NodeId {
        let id = NodeId(self.next_id);
        self.next_id = self.next_id.checked_add(1).expect("node IDs exhausted");
        self.nodes.insert(id, create(id));
        id
    }

    pub(super) fn restore(&mut self, node: Node) -> bool {
        if node.id.0 < self.next_id
            && let Entry::Vacant(entry) = self.nodes.entry(node.id)
        {
            entry.insert(node);
            return true;
        }
        false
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
    fn stale_key_cannot_mutate_or_remove_replacement() {
        let mut arena = NodeArena::default();
        let old = arena.insert_with_key(node);
        arena.remove(old).unwrap();
        let new = arena.insert_with_key(node);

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
        let id = arena.insert_with_key(node);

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
        let id = arena.insert_with_key(node);

        let removed = arena.remove(id).unwrap();

        assert_eq!(removed.id(), id);
        assert!(arena.get(id).is_none());
        assert!(arena.get_mut(id).is_none());
        assert!(arena.remove(id).is_none());
        assert!(arena.is_empty());
    }
}
