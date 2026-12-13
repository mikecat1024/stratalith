use super::admission::ApplyError;
use super::element::{OperationId, TextEdit, TextOperation};
use crate::undo::UndoneGroups;
#[cfg(verus_keep_ghost)]
use crate::undo_update::{advance, processed, safe, stopped, targets as target_ids, write};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

type Groups = UndoneGroups<OperationId, (u64, OperationId)>;

impl TextOperation {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(groups).well_formed(),
        ensures final(groups).well_formed(), r.is_ok() == safe(old(groups), *self),
            r.is_ok() ==> processed(old(groups), final(groups), target_ids(*self), write(*self)),
            r.is_err() ==> r == Err(ApplyError::ConflictingOperation(self.id))
                && exists|i: int| #[trigger] stopped(old(groups), final(groups), *self, i),
    ))]
    pub(super) fn update_undo_groups(&self, groups: &mut Groups) -> Result<(), ApplyError> {
        let TextEdit::SetUndone { targets, undone } = &self.edit else {
            return Ok(());
        };
        #[cfg(verus_keep_ghost)]
        proof! { crate::operation_order::order_laws(); }
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant i <= targets.len(), groups.well_formed(),
                processed(old(groups), groups, targets@.take(i as int), write(*self)),
                target_ids(*self) == targets@, write(*self) == ((self.timestamp, self.id), *undone),
                vstd::laws_cmp::obeys_cmp::<OperationId>(), vstd::laws_cmp::obeys_cmp_concrete_eq::<OperationId>(),
            decreases targets.len() - i,
        ))]
        while i < targets.len() {
            let target = targets[i];
            #[cfg(verus_keep_ghost)]
            proof_decl! { let ghost before = *groups; }
            #[cfg(verus_keep_ghost)]
            proof! {
                if let Some((stamp, _)) = before.latest(target) {
                    crate::undo_order::pair(write(*self).0, stamp);
                }
            }
            let result = groups.set_undone(target, (self.timestamp, self.id), *undone);
            #[cfg(verus_keep_ghost)]
            proof! { advance(old(groups), &before, groups, *self, i as int, result.is_err()); }
            if result.is_err() {
                return Err(ApplyError::ConflictingOperation(self.id));
            }
            i += 1;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(targets@.take(i as int) =~= targets@);
            assert forall|id: OperationId| #[trigger] target_ids(*self).contains(id)
                implies !crate::undo_update::collision(old(groups).latest(id), write(*self)) by {
                assert(groups.latest(id) == crate::undo_update::select(old(groups).latest(id), write(*self)));
            }
        }
        Ok(())
    }
}

#[cfg(verus_keep_ghost)]
use crate::undo_history::{self, consistent, holds};

// Reconstruct membership at a saved revision from its committed prefix.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires consistent(records@),
    ensures r.well_formed(), holds(records@, records.len() as int, &r),
))]
pub(super) fn restore(records: &[TextOperation]) -> Groups {
    let mut groups = Groups::empty();
    #[cfg(verus_keep_ghost)]
    proof! { undo_history::start(records@, &groups); }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= records.len(), groups.well_formed(), consistent(records@),
            holds(records@, i as int, &groups),
        decreases records.len() - i,
    ))]
    while i < records.len() {
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost prior = groups; }
        #[cfg(verus_keep_ghost)]
        proof! { undo_history::ready(records@, i as int, &groups); }
        records[i]
            .update_undo_groups(&mut groups)
            .expect("committed operations have consistent undo timestamps");
        #[cfg(verus_keep_ghost)]
        proof! { undo_history::advance(records@, i as int, &prior, &groups); }
        i += 1;
    }
    groups
}
