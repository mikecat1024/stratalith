use super::{OperationId, UndoState};
#[cfg(verus_keep_ghost)]
use crate::{operation_order, undo_order, undo_update::{collision, processed, select}};
#[cfg(verus_keep_ghost)]
use vstd::{laws_cmp::{obeys_cmp, obeys_cmp_concrete_eq}, prelude::*};

#[cfg(verus_keep_ghost)]
verus! {
pub(crate) open spec fn safe(
    groups: &UndoState, id: OperationId, targets: Seq<OperationId>, undone: bool,
) -> bool {
    forall|k: OperationId| #[trigger] targets.contains(k) ==>
        !collision(groups.latest(k), ((id.sequence, id), undone))
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(
    requires old(groups).well_formed(), safe(old(groups), id, targets@, undone),
    ensures final(groups).well_formed(),
        processed(old(groups), final(groups), targets@, ((id.sequence, id), undone)),
))]
pub(super) fn update(groups: &mut UndoState, id: OperationId, targets: &[OperationId], undone: bool) {
    #[cfg(verus_keep_ghost)]
    proof! { operation_order::order_laws(); }
    let stamp = (id.sequence, id);
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= targets.len(), groups.well_formed(), stamp == (id.sequence, id),
            obeys_cmp::<OperationId>(), obeys_cmp_concrete_eq::<OperationId>(),
            safe(old(groups), id, targets@, undone),
            processed(old(groups), groups, targets@.take(i as int), (stamp, undone)),
        decreases targets.len() - i,
    ))]
    while i < targets.len() {
        let target = targets[i];
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost before = *groups; }
        #[cfg(verus_keep_ghost)]
        proof! {
            if let Some((prior, _)) = before.latest(target) {
                undo_order::pair(stamp, prior);
            }
            // A repeated target either kept a later write or already holds this one.
            assert(targets@.contains(target));
            assert(!collision(before.latest(target), (stamp, undone)));
        }
        groups.set_undone(target, stamp, undone).expect("unique committed operation");
        #[cfg(verus_keep_ghost)]
        proof! {
            let prefix = targets@.take(i as int);
            let next = targets@.take(i + 1);
            assert(next =~= prefix.push(target));
            prefix.lemma_push_to_set_commute(target);
            assert forall|k: OperationId| #[trigger] next.contains(k) ==
                (prefix.contains(k) || k == target) by {
                assert(next.to_set().contains(k) == next.contains(k));
            }
            assert(groups.latest(target) == select(old(groups).latest(target), (stamp, undone)));
            assert(processed(old(groups), groups, next, (stamp, undone)));
        }
        i += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! { assert(targets@.take(i as int) =~= targets@); }
}
