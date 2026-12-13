use super::{Document, NodeArena, NodeId};
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, std_specs::iter::IteratorSpec};

#[cfg(verus_keep_ghost)]
verus! {
broadcast use vstd::std_specs::iter::group_iter_axioms;

impl Document {
    pub open(crate) spec fn next_unissued(&self) -> u64 { self.arena.next_id }
}

#[verifier::prophetic]
pub open(crate) spec fn supply<I: Iterator<Item = NodeId>>(ids: I, next: u64) -> bool {
    &&& ids.obeys_prophetic_iter_laws()
    &&& ids.remaining().len() == u64::MAX as int - next
    &&& ids.produces().len() == ids.remaining().len()
    &&& forall|i: int| 0 <= i < ids.remaining().len() && #[trigger] ids.produces()[i]
        ==> ids.remaining()[i].0 == next + i
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == NodeId(number)))]
fn node_id(number: u64) -> NodeId {
    NodeId(number)
}

impl NodeArena {
    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures supply(r, self.next_id)))]
    pub(super) fn unissued_ids(&self) -> impl Iterator<Item = NodeId> + use<> {
        (self.next_id..u64::MAX).map(node_id)
    }
}

impl Document {
    /// IDs for new nodes in a transaction against this revision, in insertion order.
    /// Previewing them does not advance the document's allocator.
    ///
    /// ```
    /// use stratalith_document::{Document, Edit, Transaction, kind};
    /// let mut doc = Document::new();
    /// let id = doc.unissued_node_ids().next().unwrap();
    ///
    /// Transaction::new([Edit::InsertNode {
    ///     id, parent: None, index: 0, kind: kind::Paragraph.into(),
    /// }]).apply(&mut doc, None)?;
    ///
    /// assert_eq!(doc.blocks(), &[id]);
    /// # Ok::<(), Box<dyn std::error::Error>>(())
    /// ```
    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures supply(r, self.next_unissued())))]
    pub fn unissued_node_ids(&self) -> impl Iterator<Item = NodeId> + use<> {
        self.arena.unissued_ids()
    }
}
