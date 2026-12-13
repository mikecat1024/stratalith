use super::{NodeId, PositionError};
#[cfg(verus_keep_ghost)]
use crate::node_map::NodeIdMap;
#[cfg(not(verus_keep_ghost))]
use stratalith_document::NodeIdMap;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

// Each parent tracks the next index in the new order and the earliest
// index in the old order that can still be kept without moving a sibling.
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
pub(super) struct Counts {
    roots: (usize, usize),
    children: NodeIdMap<(usize, usize)>,
}

#[cfg(verus_keep_ghost)]
verus! {
impl Counts {
    pub(crate) closed spec fn valid(&self) -> bool {
        self.children.valid()
    }

    pub(crate) closed spec fn at(&self, p: Option<NodeId>) -> (usize, usize) {
        let m = self.children.entries();
        match p {
            None => self.roots,
            Some(id) => if m.contains_key(id.0) { m[id.0] } else { (0, 0) },
        }
    }
}
}

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
impl Counts {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r.valid(), forall|p: Option<NodeId>| #[trigger] r.at(p) == (0, 0),
    ))]
    pub(super) fn new() -> Self {
        Self {
            roots: (0, 0),
            children: NodeIdMap::new(),
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.valid(),
        ensures r == self.at(p),
    ))]
    pub(super) fn read(&self, p: Option<NodeId>) -> (usize, usize) {
        match p {
            None => self.roots,
            Some(id) => self.children.get(id).copied().unwrap_or((0, 0)),
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).valid(), index == old(self).at(p).0,
        ensures final(self).valid(),
            if index == usize::MAX {
                r == Err(PositionError::UnrepresentableDocument) && *final(self) == *old(self)
            } else {
                r == Ok(()) && final(self).at(p) == ((index + 1) as usize, next_min)
            },
            forall|q: Option<NodeId>| q != p ==> #[trigger] final(self).at(q) == old(self).at(q),
    ))]
    pub(super) fn advance(
        &mut self,
        p: Option<NodeId>,
        index: usize,
        next_min: usize,
    ) -> Result<(), PositionError> {
        let next = index
            .checked_add(1)
            .ok_or(PositionError::UnrepresentableDocument)?;
        match p {
            None => self.roots = (next, next_min),
            Some(id) => {
                self.children.insert(id, (next, next_min));
            }
        }
        Ok(())
    }
}
