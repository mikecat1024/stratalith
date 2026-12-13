use super::{Document, NodeId, placement::DocumentError};
use crate::Edit;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {
pub(crate) open spec fn retired(doc: Document, edit: Edit) -> Option<NodeId> {
    match edit {
        Edit::InsertNode { id, .. } if id.0 < doc.arena.next_id
            && !doc.arena.nodes@.contains_key(id.0) => Some(id),
        _ => None,
    }
}

pub(crate) open spec fn permitted(doc: Document, edits: Seq<Edit>) -> bool {
    forall|i: int| 0 <= i < edits.len() ==> retired(doc, #[trigger] edits[i]).is_none()
}

impl Document {
    pub open(crate) spec fn issued(&self, id: NodeId) -> bool {
        id.0 < self.arena.next_id
    }
}
}

impl Document {
    /// Returns whether this document has already issued `id`, including
    /// IDs of deleted or hidden nodes. Check membership with [`Self::node`].
    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == self.issued(id),))]
    pub fn previously_issued(&self, id: NodeId) -> bool {
        id.0 < self.arena.next_id
    }

    // Check the starting revision so a move can remove and reinsert a live
    // node. The insertion itself checks availability in the staged tree.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.arena.indexed(),
        ensures
            r.is_ok() == permitted(*self, edits@),
            r.is_err() ==> exists|i: int| 0 <= i < edits@.len() && {
                let bad = retired(*self, #[trigger] edits@[i]);
                &&& bad.is_some() && r == Err(DocumentError::NodeUnavailable(bad.unwrap()))
                &&& forall|j: int| 0 <= j < i ==> retired(*self, #[trigger] edits@[j]).is_none()
            },
    ))]
    pub(crate) fn check_insertion_ids(&self, edits: &[Edit]) -> Result<(), DocumentError> {
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                self.arena.indexed(), i <= edits.len(),
                forall|j: int| 0 <= j < i ==> retired(*self, #[trigger] edits@[j]).is_none(),
            decreases edits.len() - i,
        ))]
        while i < edits.len() {
            if let Edit::InsertNode { id, .. } = &edits[i] {
                if self.previously_issued(*id) && self.arena.get(*id).is_none() {
                    #[cfg(verus_keep_ghost)]
                    proof! { assert(retired(*self, edits@[i as int]) == Some(*id)); }
                    return Err(DocumentError::NodeUnavailable(*id));
                }
            }
            i += 1;
        }
        Ok(())
    }
}
