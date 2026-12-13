use super::{EditGroup, HistoryCommand, LamportClock, OperationId, Selection, UndoHistory};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {
pub(super) open spec fn issued(writer: [u8; 16], time: int) -> OperationId {
    OperationId { writer, sequence: time as u64, operation: 0 }
}
}

// The replica callback receives only the operations of the selected group.
// Publish local history, selection and time together after it succeeds.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires old(history).valid(),
        match old(history).target(command) {
            Some((i, _)) => old(clock).time() < u64::MAX ==> (forall|s: &mut S|
                *s == *old(state) ==> #[trigger] update.requires((
                &old(history).entries()[i as int].operations,
                issued(writer, old(clock).time() + 1), command is Undo, s,
            ))),
            None => true,
        },
    ensures final(history).valid(), final(history).entries() == old(history).entries(),
        r != Ok(true) ==> *final(history) == *old(history)
            && *final(selection) == *old(selection) && *final(clock) == *old(clock),
        (r == Ok(false)) == old(history).target(command).is_none(),
        match old(history).target(command) {
            None => *final(state) == *old(state),
            Some((i, next)) => {
                let g = old(history).entries()[i as int];
                let time = old(clock).time();
                if time == u64::MAX { r == Err(exhausted) && *final(state) == *old(state) } else {
                    &&& match r {
                        Ok(_) => {
                            &&& exists|s: &mut S| *s == *old(state) && *final(s) == *final(state)
                                && #[trigger] update.ensures((&g.operations, issued(writer, time + 1), command is Undo, s), Ok(()))
                            &&& final(history).boundary() == next && !final(history).is_open()
                            &&& crate::local_history::moved(*old(history), *final(history), next)
                            &&& final(clock).time() == time + 1
                            &&& *final(selection) == if command is Undo { g.before } else { g.after }
                        },
                        Err(e) => exists|s: &mut S| *s == *old(state) && *final(s) == *final(state)
                            && #[trigger] update.ensures((&g.operations, issued(writer, time + 1), command is Undo, s), Err(e)),
                    }
                }
            },
        },
))]
pub(super) fn apply<S, E, F: FnOnce(&Vec<OperationId>, OperationId, bool, &mut S) -> Result<(), E>>(
    history: &mut UndoHistory<EditGroup>,
    selection: &mut Selection,
    clock: &mut LamportClock,
    writer: [u8; 16],
    command: HistoryCommand,
    exhausted: E,
    state: &mut S,
    update: F,
) -> Result<bool, E> {
    let Some(group) = history.target_group(command) else {
        return Ok(false);
    };
    let Some(id) = super::issue::next(writer, clock) else {
        return Err(exhausted);
    };
    let undo = matches!(command, HistoryCommand::Undo);
    let destination = if undo { group.before } else { group.after };
    let run = {
        #[cfg_attr(verus_keep_ghost, verus_spec(r =>
            requires forall|t: &mut S| *t == *old(s) ==> #[trigger] update.requires((&g.operations, id, undo, t)),
            ensures exists|t: &mut S| *t == *old(s) && *final(t) == *final(s)
                && #[trigger] update.ensures((&g.operations, id, undo, t), r),
        ))]
        |g: &EditGroup, s: &mut S| -> Result<(), E> { update(&g.operations, id, undo, s) }
    };
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(id == issued(writer, old(clock).time() + 1));
        assert forall|s: &mut S| *s == *old(state) implies #[trigger] run.requires((group, s)) by {
            assert forall|t: &mut S| *t == *s implies
                #[trigger] update.requires((&group.operations, id, undo, t)) by {}
        }
    }
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost selected = *group; }
    let outcome = history.try_apply_with(command, state, run);
    #[cfg(verus_keep_ghost)]
    proof! {
        let result = if outcome.is_ok() { Ok(()) } else { Err(outcome.unwrap_err()) };
        let s = choose|s: &mut S| *s == *old(state) && *final(s) == *state
            && #[trigger] run.ensures((&selected, s), result);
        let t = choose|t: &mut S| *t == *s && *final(t) == *final(s)
            && #[trigger] update.ensures((&selected.operations, id, undo, t), result);
        assert(update.ensures((&selected.operations, id, undo, t), result));
        assert(*t == *old(state) && *final(t) == *state);
    }
    outcome?;
    *selection = destination;
    clock.observe(id.sequence);
    Ok(true)
}
