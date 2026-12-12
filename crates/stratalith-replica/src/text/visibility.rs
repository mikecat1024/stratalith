use super::element::OperationId;
use super::run::Run;
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, std_specs::btree::btree_set_wf, std_specs::iter::IteratorSpec};

#[cfg(verus_keep_ghost)]
verus! {
#[verifier::prophetic]
pub(super) open spec fn enabled<F: Fn(&OperationId) -> bool>(active: F, id: OperationId) -> bool {
    choose|v: bool| active.ensures((&id,), v)
}

#[verifier::prophetic]
pub(super) open spec fn stable<F: Fn(&OperationId) -> bool>(active: F) -> bool {
    forall|id: OperationId| #![trigger enabled(active, id)] #![trigger active.requires((&id,))] {
        &&& active.requires((&id,))
        &&& forall|v: bool| active.ensures((&id,), v) ==> enabled(active, id) == v
    }
}

#[verifier::prophetic]
pub(super) open spec fn shown<F: Fn(&OperationId) -> bool>(active: F, r: Run) -> bool {
    enabled(active, r.first.insertion)
        && forall|id: OperationId| #[trigger] r.deletions@.contains(id) ==> !enabled(active, id)
}
}

impl Run {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires stable(active), btree_set_wf(&self.deletions),
        ensures r == shown(active, *self),
    ))]
    pub(super) fn visible<F: Fn(&OperationId) -> bool>(&self, active: F) -> bool {
        if !active(&self.first.insertion) {
            return false;
        }
        #[cfg(verus_keep_ghost)]
        proof! { crate::operation_order::order_laws(); }
        let mut marks = self.deletions.iter();
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost all = marks.remaining(); }
        let deleted = marks.any(active);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(all.unref().to_set() == self.deletions@);
            all.unref().to_set_ensures();
            if deleted {
                let i = all.len() - marks.remaining().len() - 1;
                assert(active.requires((all[i],)));
                assert(active.ensures((all[i],), true));
                assert(enabled(active, *all[i]));
                assert(self.deletions@.contains(all.unref()[i]));
            } else {
                assert forall|id: OperationId| #[trigger] self.deletions@.contains(id)
                    implies !enabled(active, id) by {
                    assert(all.unref().contains(id));
                    let i = choose|i: int| 0 <= i < all.len() && all.unref()[i] == id;
                    assert(active.requires((all[i],)));
                    assert(active.ensures((all[i],), false));
                }
            }
        }
        !deleted
    }
}
