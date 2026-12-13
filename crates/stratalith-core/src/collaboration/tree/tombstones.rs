use super::{OperationId, builtin::FIRST_TEXT};
use std::collections::BTreeSet;
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, std_specs::btree::btree_set_wf};

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
pub(crate) struct Tombstones {
    removed: BTreeSet<OperationId>,
}

#[cfg(verus_keep_ghost)]
verus! {
broadcast use {
    vstd::std_specs::btree::lemma_btree_set_contains_ensures_if_obeys_cmp_concrete_eq,
    vstd::std_specs::btree::lemma_btree_set_insert_ensures_if_obeys_cmp_concrete_eq,
    vstd::std_specs::btree::lemma_btree_set_remove_ensures_if_obeys_cmp_concrete_eq,
};

impl Tombstones {
    pub(crate) closed spec fn valid(&self) -> bool {
        btree_set_wf(&self.removed)
    }

    pub(crate) closed spec fn keys(&self) -> Set<OperationId> {
        self.removed@
    }
}
}

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
impl Tombstones {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r.valid(), r.keys() == Set::empty().insert(FIRST_TEXT),
    ))]
    pub(super) fn seeded() -> Self {
        let mut result = Self { removed: BTreeSet::new() };
        result.mark(FIRST_TEXT);
        result
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.valid(),
        ensures r == self.keys().contains(key),
    ))]
    pub(super) fn contains(&self, key: OperationId) -> bool {
        #[cfg(verus_keep_ghost)]
        proof! { crate::operation_order::order_laws(); }
        self.removed.contains(&key)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires old(self).valid(),
        ensures final(self).valid(), final(self).keys() == old(self).keys().insert(key),
    ))]
    pub(super) fn mark(&mut self, key: OperationId) {
        #[cfg(verus_keep_ghost)]
        proof! { crate::operation_order::order_laws(); }
        self.removed.insert(key);
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires old(self).valid(),
        ensures final(self).valid(), final(self).keys() == old(self).keys().remove(key),
    ))]
    pub(super) fn clear(&mut self, key: OperationId) {
        #[cfg(verus_keep_ghost)]
        proof! { crate::operation_order::order_laws(); }
        self.removed.remove(&key);
    }
}
