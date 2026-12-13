use super::id::NodeId;
use std::collections::HashMap;
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, std_specs::hash::*};

/// Associates values with node IDs from one document.
///
/// Removing a node from the document leaves its entry in this map.
#[derive(Clone, Debug, PartialEq, Eq)]
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
pub struct NodeIdMap<T> {
    values: HashMap<u64, T>,
}

#[cfg(verus_keep_ghost)]
verus! {
broadcast use vstd::std_specs::hash::group_hash_axioms;

impl<T> NodeIdMap<T> {
    pub(crate) closed spec fn raw(&self) -> &HashMap<u64, T> {
        &self.values
    }

    pub open(crate) spec fn valid(&self) -> bool {
        hash_map_inv(self.raw())
    }

    pub open(crate) spec fn entries(&self) -> Map<u64, T> {
        self.raw()@
    }

    pub open(crate) spec fn lookup(&self, id: NodeId, r: Option<&T>) -> bool {
        &&& r.is_some() == self.entries().contains_key(id.0)
        &&& r.is_some() ==> *r.unwrap() == self.entries()[id.0]
    }

    pub open(crate) spec fn inserted(&self, id: NodeId, value: T, r: Option<T>, next: &Self) -> bool {
        &&& next.entries() == self.entries().insert(id.0, value)
        &&& r.is_some() == self.entries().contains_key(id.0)
        &&& r.is_some() ==> r.unwrap() == self.entries()[id.0]
    }
}
}

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
impl<T> Default for NodeIdMap<T> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r.valid(), r.entries() == Map::empty(),
    ))]
    fn default() -> Self {
        Self::new()
    }
}

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
impl<T> NodeIdMap<T> {
    /// Creates an empty map.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r.valid(), r.entries() == Map::empty(),
    ))]
    pub fn new() -> Self {
        Self { values: HashMap::new() }
    }

    /// Returns the value associated with `id`, or `None` if absent.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.valid(),
        ensures self.lookup(id, r),
    ))]
    pub fn get(&self, id: NodeId) -> Option<&T> {
        self.values.get(&id.0)
    }

    /// Associates `value` with `id` and returns the previous value, if any.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).valid(),
        ensures final(self).valid(), old(self).inserted(id, value, r, final(self)),
    ))]
    pub fn insert(&mut self, id: NodeId, value: T) -> Option<T> {
        self.values.insert(id.0, value)
    }
}
