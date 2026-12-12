use super::id::{self, NodeId};
use std::collections::HashMap;
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, std_specs::hash::*};

#[cfg(verus_keep_ghost)]
verus! {
broadcast use vstd::std_specs::hash::group_hash_axioms;
}

#[derive(Clone)]
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
pub(super) struct Store<T> {
    pub(super) nodes: HashMap<u64, T>,
    pub(super) next_id: u64,
}

#[cfg(verus_keep_ghost)]
verus! {
impl<T> Store<T> {
    pub(super) open spec fn valid(&self) -> bool {
        &&& hash_map_inv(&self.nodes)
        &&& forall|k: u64| #[trigger] self.nodes@.contains_key(k) ==> k < self.next_id
    }
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.valid(), r.nodes@ == Map::<u64, T>::empty(), r.next_id == 0,
))]
pub(super) fn empty<T>() -> Store<T> {
    Store { nodes: HashMap::new(), next_id: 0 }
}

impl<T> Store<T> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).valid(), old(self).next_id < u64::MAX,
            create.requires((NodeId(old(self).next_id),)),
        ensures final(self).valid(), r.0 == old(self).next_id,
            final(self).next_id == old(self).next_id + 1,
            !old(self).nodes@.contains_key(r.0),
            final(self).nodes@ == old(self).nodes@.insert(r.0, final(self).nodes@[r.0]),
            create.ensures((r,), final(self).nodes@[r.0]),
    ))]
    pub(super) fn insert_with_new_id(&mut self, create: impl FnOnce(NodeId) -> T) -> NodeId {
        let id = id::issue(&mut self.next_id).expect("node IDs exhausted");
        self.nodes.insert(id.0, create(id));
        id
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).valid(), id.0 < u64::MAX,
        ensures final(self).valid(),
            r == (id.0 <= old(self).next_id && !old(self).nodes@.contains_key(id.0)),
            final(self).nodes@ == if r { old(self).nodes@.insert(id.0, value) } else { old(self).nodes@ },
            final(self).next_id == if id.0 == old(self).next_id { old(self).next_id + 1 } else { old(self).next_id as int },
    ))]
    pub(super) fn insert_supplied(&mut self, id: NodeId, value: T) -> bool {
        if id.0 > self.next_id || self.nodes.contains_key(&id.0) {
            return false;
        }
        if id.0 == self.next_id {
            id::issue(&mut self.next_id).expect("node IDs exhausted");
        }
        self.nodes.insert(id.0, value);
        true
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.valid(),
        ensures r.is_some() == self.nodes@.contains_key(id.0),
            r.is_some() ==> *r.unwrap() == self.nodes@[id.0],
    ))]
    pub(super) fn get(&self, id: NodeId) -> Option<&T> {
        self.nodes.get(&id.0)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).valid(),
        ensures final(self).valid(), final(self).next_id == old(self).next_id,
            r.is_some() == old(self).nodes@.contains_key(id.0),
            match r {
                Some(v) => *v == old(self).nodes@[id.0]
                    && final(self).nodes@ == old(self).nodes@.insert(id.0, *final(v)),
                None => final(self).nodes@ == old(self).nodes@,
            },
    ))]
    pub(super) fn get_mut(&mut self, id: NodeId) -> Option<&mut T> {
        match self.nodes.entry(id.0) {
            std::collections::hash_map::Entry::Occupied(entry) => Some(entry.into_mut()),
            std::collections::hash_map::Entry::Vacant(entry) => {
                let _ = entry.into_key();
                None
            }
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).valid(),
        ensures final(self).valid(), final(self).next_id == old(self).next_id,
            final(self).nodes@ == old(self).nodes@.remove(id.0),
            r.is_some() == old(self).nodes@.contains_key(id.0),
            r.is_some() ==> r.unwrap() == old(self).nodes@[id.0],
    ))]
    pub(super) fn remove(&mut self, id: NodeId) -> Option<T> {
        self.nodes.remove(&id.0)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r == self.nodes@.len(),
    ))]
    pub(super) fn len(&self) -> usize {
        self.nodes.len()
    }
}
