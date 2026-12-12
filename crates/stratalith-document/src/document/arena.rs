use crate::Node;
use super::store::{self, Store};

pub use super::id::NodeId;
pub(super) type NodeArena = Store<Node>;

impl Default for NodeArena {
    fn default() -> Self {
        store::empty()
    }
}

impl NodeArena {
    pub(super) fn unissued_ids(&self) -> impl Iterator<Item = NodeId> + use<> {
        (self.next_id..u64::MAX).map(NodeId)
    }

    pub(super) fn insert_with_supplied_id(
        &mut self,
        node: Node,
    ) -> Result<(), super::DocumentError> {
        let id = node.id();
        if self.register_node(node) {
            Ok(())
        } else {
            Err(super::DocumentError::NodeUnavailable(id))
        }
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
    use crate::NodeKind;

    #[test]
    fn stale_key_cannot_mutate_or_remove_replacement() {
        let mut arena = NodeArena::default();
        let old = arena.allocate_node(None, NodeKind::from(kind::Paragraph));
        arena.remove(old).unwrap();
        let new = arena.allocate_node(None, NodeKind::from(kind::Paragraph));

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
        let id = arena.allocate_node(None, NodeKind::from(kind::Paragraph));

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
        let id = arena.allocate_node(None, NodeKind::from(kind::Paragraph));

        let removed = arena.remove(id).unwrap();

        assert_eq!(removed.id(), id);
        assert!(arena.get(id).is_none());
        assert!(arena.get_mut(id).is_none());
        assert!(arena.remove(id).is_none());
        assert!(arena.is_empty());
    }
}
