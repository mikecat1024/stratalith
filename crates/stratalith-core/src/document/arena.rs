#[cfg(verus_keep_ghost)]
#[path = "free_list.rs"]
mod free_list;

use crate::NodeKind;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// Identifies a node within its document by slot and generation.
#[cfg_attr(verus_keep_ghost, derive(vstd::prelude::Structural))]
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
pub struct NodeId {
    index: usize,
    generation: u64,
}

/// Owns nodes in an arena; roots and parent-child relationships use node IDs.
///
/// ```
/// use stratalith_core::builder::{document, paragraph, strong, text};
///
/// let (mut bold, mut content) = (None, None);
///
/// let doc = document([paragraph([
///     strong([text("Hello").capture(&mut content)]).capture(&mut bold),
/// ])]).unwrap();
///
/// assert_eq!(doc.node(bold.unwrap()).unwrap().children(), &[content.unwrap()]);
/// assert_eq!(doc.nodes().count(), 3);
/// ```
///
/// Parent-child relationships cannot be changed through a borrowed node:
///
/// ```compile_fail
/// use stratalith_core::builder::{document, paragraph};
/// let doc = document([paragraph([])]).unwrap();
/// let id = doc.blocks()[0];
/// doc.node(id).unwrap().children.push(id);
/// ```
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
pub struct Document {
    pub(super) blocks: Vec<NodeId>,
    pub(super) arena: NodeArena,
}

/// A stored node. Only Document can create nodes or change their relationships.
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
#[derive(Debug, Clone)]
pub struct Node {
    pub(super) id: NodeId,
    pub(super) parent: Option<NodeId>,
    pub(super) kind: NodeKind,
    pub(super) children: Vec<NodeId>,
}

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
#[derive(Clone, Default)]
pub(super) struct NodeArena {
    slots: Vec<Slot>,
    free_head: Option<usize>,
    len: usize,
    // Highest generation issued, or reserved for allocations after a history restore.
    generation: u64,
}

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
#[derive(Clone)]
enum Slot {
    Occupied {
        generation: u64,
        node: Node,
    },
    Vacant {
        generation: u64,
        next: Option<usize>,
    },
    Retired,
}

#[cfg(verus_keep_ghost)]
verus! {
impl NodeArena {
    pub(super) closed spec fn unchanged_free(&self, b: NodeArena) -> bool {
        &&& self.free_head == b.free_head
        &&& self.slots.len() == b.slots.len()
        &&& forall|k: int| 0 <= k < self.slots.len() && self.slots@[k] is Vacant ==> #[trigger] b.slots@[k] == self.slots@[k]
    }

    pub(super) proof fn same_chain(&self, b: NodeArena)
        requires self.unchanged_free(b), self.free_valid(),
        ensures b.free_valid(),
    { free_list::unchanged(*self, b); }

    pub(super) closed spec fn can_insert(&self) -> bool {
        self.len < usize::MAX && match self.free_head {
            Some(i) => i < self.slots.len() && self.slots@[i as int] is Vacant,
            None => self.slots.len() < usize::MAX,
        }
    }

    pub(super) closed spec fn count(&self) -> usize { self.len }

    pub(super) closed spec fn epoch(&self) -> u64 { self.generation }

    pub(super) closed spec fn lookup(&self, id: NodeId) -> Option<Node> {
        if id.index >= self.slots.len() { None } else {
            match self.slots@[id.index as int] {
                Slot::Occupied { generation, node } if generation == id.generation => Some(node),
                _ => None,
            }
        }
    }
}
}

impl NodeArena {
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires old(self).epoch() < u64::MAX, previous.epoch() < u64::MAX,
        ensures
            old(self).free_valid() ==> final(self).free_valid(),
            final(self).epoch() > previous.epoch(),
            final(self).epoch() > old(self).epoch(),
            forall|id: NodeId| #[trigger] final(self).lookup(id) == old(self).lookup(id),
    ))]
    pub(super) fn resume(&mut self, previous: &Self) {
        self.generation = previous
            .generation
            .max(self.generation)
            .checked_add(1)
            .expect("node ID generations exhausted");
        #[cfg(verus_keep_ghost)]
        proof! { if old(self).free_valid() { free_list::unchanged(*old(self), *self); } }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).can_insert(),
        ensures
            old(self).free_valid() ==> final(self).free_valid(),
            old(self).lookup(r).is_none(),
            final(self).lookup(r).is_some(),
            final(self).lookup(r).unwrap().id == r,
            final(self).lookup(r).unwrap().parent == parent,
            final(self).lookup(r).unwrap().kind == kind,
            final(self).lookup(r).unwrap().children@.len() == 0,
            final(self).count() == old(self).count() + 1,
            final(self).epoch() >= old(self).epoch(),
            forall|other: NodeId| other != r ==> #[trigger] final(self).lookup(other) == old(self).lookup(other),
    ))]
    pub(super) fn insert(&mut self, parent: Option<NodeId>, kind: NodeKind) -> NodeId {
        let id = match self.free_head {
            Some(index) => {
                let Slot::Vacant { generation, next } = self.slots[index] else {
                    unreachable!("free list contains only vacant slots");
                };
                self.generation = self.generation.max(generation);
                let generation = self.generation;
                let id = NodeId { index, generation };
                let node = Node {
                    id,
                    parent,
                    kind,
                    children: Vec::new(),
                };
                self.slots[index] = Slot::Occupied { generation, node };
                self.free_head = next;
                id
            }
            None => {
                let id = NodeId {
                    index: self.slots.len(),
                    generation: self.generation,
                };
                let node = Node {
                    id,
                    parent,
                    kind,
                    children: Vec::new(),
                };
                self.slots.push(Slot::Occupied {
                    generation: id.generation,
                    node,
                });
                id
            }
        };
        self.len += 1;
        #[cfg(verus_keep_ghost)]
        proof! {
            if old(self).free_valid() {
                if let Some(i) = old(self).free_head { free_list::pop(*old(self), *self, i); }
                else { free_list::empty(*self); }
            }
        }
        id
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures (match r { Some(node) => Some(*node), None => None }) == self.lookup(id),
    ))]
    pub(super) fn get(&self, id: NodeId) -> Option<&Node> {
        match self.slots.get(id.index)? {
            Slot::Occupied { generation, node } if *generation == id.generation => Some(node),
            _ => None,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            old(self).unchanged_free(*final(self)),
            r.is_some() == old(self).lookup(id).is_some(),
            final(self).count() == old(self).count(),
            r.is_some() ==> *r.unwrap() == old(self).lookup(id).unwrap(),
            r.is_some() ==> final(self).lookup(id) == Some(*final(r.unwrap())),
            r.is_none() ==> final(self).lookup(id).is_none(),
            forall|other: NodeId| other != id ==> #[trigger] final(self).lookup(other) == old(self).lookup(other),
    ))]
    pub(super) fn get_mut(&mut self, id: NodeId) -> Option<&mut Node> {
        match self.slots.get_mut(id.index)? {
            Slot::Occupied { generation, node } => {
                if *generation == id.generation {
                    Some(node)
                } else {
                    None
                }
            }
            _ => None,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).lookup(id).is_some() ==> old(self).count() > 0,
        ensures
            old(self).free_valid() ==> final(self).free_valid(),
            r == old(self).lookup(id),
            final(self).lookup(id).is_none(),
            final(self).count() + (if r.is_some() { 1int } else { 0 }) == old(self).count(),
            forall|other: NodeId| other != id ==> #[trigger] final(self).lookup(other) == old(self).lookup(other),
    ))]
    pub(super) fn remove(&mut self, id: NodeId) -> Option<Node> {
        self.get(id)?;
        let mut removed = Slot::Retired;
        std::mem::swap(&mut self.slots[id.index], &mut removed);
        let Slot::Occupied { generation, node } = removed else {
            unreachable!("the validated slot is occupied");
        };
        // Never wrap generations: retire the slot rather than revive an old ID.
        if let Some(generation) = generation.checked_add(1) {
            self.slots[id.index] = Slot::Vacant {
                generation,
                next: self.free_head,
            };
            self.free_head = Some(id.index);
        }
        self.len -= 1;
        #[cfg(verus_keep_ghost)]
        proof! {
            if old(self).free_valid() {
                if generation < u64::MAX { free_list::push(*old(self), *self, id.index); }
                else { free_list::unchanged(*old(self), *self); }
            }
        }
        Some(node)
    }

    #[cfg(test)]
    pub(super) fn len(&self) -> usize {
        self.len
    }

    #[cfg(test)]
    pub(super) fn is_empty(&self) -> bool {
        self.len == 0
    }

    #[cfg(test)]
    pub(super) fn capacity(&self) -> usize {
        self.slots.capacity()
    }
}

#[cfg(verus_keep_ghost)]
verus! {
impl Document {
    pub closed spec fn lookup(&self, id: NodeId) -> Option<Node> { self.arena.lookup(id) }
    pub(super) proof fn empty_facts(&self)
        requires self.empty_tree(),
        ensures self.blocks@ == Seq::<NodeId>::empty(), self.arena.can_insert(), self.arena.free_valid(),
            forall|id: NodeId| #[trigger] self.arena.lookup(id) == None,
    { assert(self.blocks@ =~= Seq::<NodeId>::empty()); }
    pub closed spec fn empty_tree(&self) -> bool {
        &&& self.blocks.len() == 0
        &&& self.arena.count() == 0
        &&& self.arena.free_valid()
        &&& self.arena.can_insert()
        &&& forall|id: NodeId| #[trigger] self.arena.lookup(id) == None
    }
}
impl Node {
    pub closed spec fn parent_id(&self) -> Option<NodeId> { self.parent }
    pub closed spec fn value(&self) -> NodeKind { self.kind }
}
}

impl Document {
    #[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
    pub fn new() -> Self {
        #[cfg(verus_keep_ghost)]
        vstd::prelude::ensures(|r: Self| [r.empty_tree()]);
        let doc = Self {
            blocks: Vec::new(),
            arena: NodeArena {
                slots: Vec::new(),
                free_head: None,
                len: 0,
                generation: 0,
            },
        };
        #[cfg(verus_keep_ghost)]
        proof! { free_list::empty(doc.arena); }
        doc
    }

    /// IDs of top-level blocks in document order.
    pub fn blocks(&self) -> &[NodeId] {
        &self.blocks
    }

    /// Looks up a live node in this document. Deleted IDs return None.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures (match r { Some(node) => Some(*node), None => None }) == self.lookup(id),
    ))]
    pub fn node(&self, id: NodeId) -> Option<&Node> {
        self.arena.get(id)
    }
}

impl Node {
    pub fn id(&self) -> NodeId {
        self.id
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == self.parent_id()))]
    pub fn parent(&self) -> Option<NodeId> {
        self.parent
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures *r == self.value()))]
    pub fn kind(&self) -> &NodeKind {
        &self.kind
    }

    pub fn children(&self) -> &[NodeId] {
        &self.children
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{BlockKind, NodeKind};

    fn node(id: NodeId) -> Node {
        Node {
            id,
            parent: None,
            kind: NodeKind::Block(BlockKind::Paragraph),
            children: Vec::new(),
        }
    }

    #[test]
    fn reuse_changes_generation_without_adding_slots() {
        let mut arena = NodeArena::default();
        let old = arena.insert(None, NodeKind::Block(BlockKind::Paragraph));
        arena.remove(old).unwrap();

        let new = arena.insert(None, NodeKind::Block(BlockKind::Paragraph));

        assert_eq!(old.index, new.index);
        assert_ne!(old.generation, new.generation);
        assert!(arena.get(old).is_none());
        assert_eq!(arena.get(new).unwrap().id(), new);
        assert_eq!(arena.slots.len(), 1);
        assert_eq!(arena.len(), 1);
    }

    #[test]
    fn stale_key_cannot_mutate_or_remove_replacement() {
        let mut arena = NodeArena::default();
        let old = arena.insert(None, NodeKind::Block(BlockKind::Paragraph));
        arena.remove(old).unwrap();
        let new = arena.insert(None, NodeKind::Block(BlockKind::Paragraph));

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
        let id = arena.insert(None, NodeKind::Block(BlockKind::Paragraph));

        arena.get_mut(id).unwrap().kind = NodeKind::Block(BlockKind::Heading {
            level: crate::HeadingLevel::H2,
        });

        assert_eq!(
            arena.get(id).unwrap().kind(),
            &NodeKind::Block(BlockKind::Heading {
                level: crate::HeadingLevel::H2
            })
        );
    }

    #[test]
    fn unknown_index_is_rejected() {
        let mut arena = NodeArena::default();
        let id = NodeId {
            index: usize::MAX,
            generation: 0,
        };

        let found = arena.get(id).is_some();
        let mutable = arena.get_mut(id).is_some();
        let removed = arena.remove(id);

        assert!(!found);
        assert!(!mutable);
        assert!(removed.is_none());
        assert!(arena.is_empty());
    }

    #[test]
    fn free_list_reuses_multiple_holes_without_disturbing_live_nodes() {
        let mut arena = NodeArena::default();
        let first = arena.insert(None, NodeKind::Block(BlockKind::Paragraph));
        let survivor = arena.insert(None, NodeKind::Block(BlockKind::Paragraph));
        let last = arena.insert(None, NodeKind::Block(BlockKind::Paragraph));
        arena.remove(first).unwrap();
        arena.remove(last).unwrap();

        let reused_last = arena.insert(None, NodeKind::Block(BlockKind::Paragraph));
        let reused_first = arena.insert(None, NodeKind::Block(BlockKind::Paragraph));

        assert_eq!(reused_last.index, last.index);
        assert_eq!(reused_first.index, first.index);
        assert_eq!(arena.get(survivor).unwrap().id(), survivor);
        assert_eq!(arena.slots.len(), 3);
        assert_eq!(arena.len(), 3);
    }

    #[test]
    fn generation_exhaustion_retires_slot_without_wrapping() {
        let mut arena = NodeArena::default();
        let initial = arena.insert(None, NodeKind::Block(BlockKind::Paragraph));
        let last = NodeId {
            index: initial.index,
            generation: u64::MAX,
        };
        arena.slots[initial.index] = Slot::Occupied {
            generation: last.generation,
            node: node(last),
        };

        let removed = arena.remove(last).unwrap();
        let new = arena.insert(None, NodeKind::Block(BlockKind::Paragraph));

        assert_eq!(removed.id(), last);
        assert_ne!(new.index, last.index);
        assert!(arena.get(initial).is_none());
        assert!(arena.get(last).is_none());
        assert!(matches!(arena.slots[last.index], Slot::Retired));
        assert_eq!(arena.len(), 1);
    }

    #[test]
    fn removal_invalidates_key_before_slot_is_reused() {
        let mut arena = NodeArena::default();
        let id = arena.insert(None, NodeKind::Block(BlockKind::Paragraph));

        let removed = arena.remove(id).unwrap();

        assert_eq!(removed.id(), id);
        assert!(arena.get(id).is_none());
        assert!(arena.get_mut(id).is_none());
        assert!(arena.remove(id).is_none());
        assert!(arena.is_empty());
    }
}
