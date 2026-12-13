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
            Some((i, _)) => old(clock).time() < u64::MAX ==> update.requires((
                &old(history).entries()[i as int].operations,
                issued(writer, old(clock).time() + 1), command is Undo,
            )),
            None => true,
        },
    ensures final(history).valid(), final(history).entries() == old(history).entries(),
        r != Ok(true) ==> *final(history) == *old(history)
            && *final(selection) == *old(selection) && *final(clock) == *old(clock),
        (r == Ok(false)) == old(history).target(command).is_none(),
        match old(history).target(command) {
            None => true,
            Some((i, next)) => {
                let g = old(history).entries()[i as int];
                let time = old(clock).time();
                if time == u64::MAX { r == Err(exhausted) } else {
                    &&& match r {
                        Ok(_) => {
                            &&& update.ensures((&g.operations, issued(writer, time + 1), command is Undo), Ok(()))
                            &&& final(history).boundary() == next && !final(history).is_open()
                            &&& crate::local_history::moved(*old(history), *final(history), next)
                            &&& final(clock).time() == time + 1
                            &&& *final(selection) == if command is Undo { g.before } else { g.after }
                        },
                        Err(e) => update.ensures((&g.operations, issued(writer, time + 1), command is Undo), Err(e)),
                    }
                }
            },
        },
))]
pub(super) fn apply<E, F: FnOnce(&Vec<OperationId>, OperationId, bool) -> Result<(), E>>(
    history: &mut UndoHistory<EditGroup>,
    selection: &mut Selection,
    clock: &mut LamportClock,
    writer: [u8; 16],
    command: HistoryCommand,
    exhausted: E,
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
            requires update.requires((&g.operations, id, undo)),
            ensures update.ensures((&g.operations, id, undo), r),
        ))]
        |g: &EditGroup| -> Result<(), E> { update(&g.operations, id, undo) }
    };
    history.try_apply(command, run)?;
    *selection = destination;
    clock.observe(id.sequence);
    Ok(true)
}
