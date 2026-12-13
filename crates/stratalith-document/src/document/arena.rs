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
        let old = arena.allocate_node(None, NodeKind::from(kind::Paragraph)).unwrap();
        arena.remove(old).unwrap();
        let new = arena.allocate_node(None, NodeKind::from(kind::Paragraph)).unwrap();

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
        let id = arena.allocate_node(None, NodeKind::from(kind::Paragraph)).unwrap();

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
    fn exhaustion_preserves_the_last_node_and_allows_its_restoration() {
        let mut arena = NodeArena::default();
        arena.next_id = u64::MAX - 1;
        let mut roots = Vec::new();
        let block = || NodeKind::from(kind::Paragraph);
        let last = arena.allocate_root(&mut roots, 0, block()).unwrap();
        assert_eq!(last, NodeId(u64::MAX - 1));
        assert!(arena.unissued_ids().next().is_none());

        assert!(arena.allocate_root(&mut roots, 0, block()).is_none());
        assert!(arena.allocate_child(last, 0, kind::SoftBreak.into()).is_none());
        assert!(arena.append_copy(&mut roots, None, block()).is_none());
        assert!(!arena.insert_with_supplied_id(&mut roots, NodeId(u64::MAX), None, 0, block()));
        assert_eq!(roots, [last]);
        assert_eq!(arena.len(), 1);
        assert!(arena.get(last).unwrap().children.is_empty());

        let saved = arena.remove(last).unwrap();
        assert!(arena.register_node(saved));
        assert_eq!(arena.next_id, u64::MAX);
        assert_eq!(arena.get(last).unwrap().id(), last);
    }

    #[test]
    fn removal_invalidates_key() {
        let mut arena = NodeArena::default();
        let id = arena.allocate_node(None, NodeKind::from(kind::Paragraph)).unwrap();

        let removed = arena.remove(id).unwrap();

        assert_eq!(removed.id(), id);
        assert!(arena.get(id).is_none());
        assert!(arena.get_mut(id).is_none());
        assert!(arena.remove(id).is_none());
        assert!(arena.is_empty());
    }
}
