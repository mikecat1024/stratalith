use crate::boundary::HistoryCommand;
use crate::local_history::{UndoHistory, closed, closed_properties, returned};
use vstd::prelude::*;

verus! {
#[verifier::prophetic]
spec fn succeeds<G, E, F: FnOnce(&G) -> Result<(), E>>(f: F, value: G) -> bool {
    &&& f.requires((&value,))
    &&& forall|result: Result<(), E>| #[trigger] f.ensures((&value,), result) ==> result == Ok(())
}

// Both commands target the same group. If it was still open the only
// lasting change to the local history is closing it.
fn roundtrip<G, E, U: FnOnce(&G) -> Result<(), E>, R: FnOnce(&G) -> Result<(), E>>(
    history: &mut UndoHistory<G>, undo: U, redo: R,
)
    requires
        old(history).valid(), old(history).boundary() > 0,
        succeeds(undo, old(history).entries()[old(history).boundary() - 1]),
        succeeds(redo, old(history).entries()[old(history).boundary() - 1]),
    ensures final(history).valid(), closed(*old(history), *final(history)),
        !old(history).is_open() ==> *final(history) == *old(history),
{
    let ghost group = history.entries()[history.boundary() - 1];
    let selected = history.target_group(HistoryCommand::Undo).unwrap();
    assert(*selected == group);
    let first = history.try_apply(HistoryCommand::Undo, undo);
    assert(first == Ok(true));
    let ghost middle = *history;
    let selected = history.target_group(HistoryCommand::Redo).unwrap();
    assert(*selected == group);
    let second = history.try_apply(HistoryCommand::Redo, redo);
    assert(second == Ok(true));
    proof {
        returned(*old(history), middle, *history);
        closed_properties(*old(history), *history);
    }
}

// Failure preserves the entire history and the exact target for a retry.
// The callback's effects outside this history remain the caller's concern.
fn retry<G, E, F: FnOnce(&G) -> Result<(), E>>(
    history: &mut UndoHistory<G>, cmd: HistoryCommand, apply: F,
) -> (r: Result<bool, E>)
    requires
        old(history).valid(),
        match old(history).target(cmd) {
            Some((i, _)) => apply.requires((&old(history).entries()[i as int],)),
            None => true,
        },
    ensures
        final(history).valid(), final(history).entries() == old(history).entries(),
        r != Ok(true) ==> *final(history) == *old(history),
        (r == Ok(false)) == old(history).target(cmd).is_none(),
        r == Ok(true) ==> {
            let i = old(history).target(cmd).unwrap().0;
            apply.ensures((&old(history).entries()[i as int],), Ok(()))
        },
{
    let previous = history.target_group(cmd);
    let ghost group = previous;
    let result = history.try_apply(cmd, apply);
    let again = history.target_group(cmd);
    assert(result != Ok(true) ==> again == group);
    result
}

fn branch<G>(history: &mut UndoHistory<G>, group: G)
    requires old(history).valid(), old(history).boundary() < usize::MAX,
    ensures
        final(history).valid(), final(history).is_open(),
        final(history).entries() == old(history).entries().take(old(history).boundary() as int).push(group),
        final(history).boundary() == old(history).boundary() + 1,
        final(history).target(HistoryCommand::Redo).is_none(),
{
    history.record(group);
    let redo = history.try_apply(HistoryCommand::Redo, |_| Ok::<(), ()>(()));
    assert(redo == Ok(false));
}

fn witness(a: u64, b: u64, c: u64) {
    let mut history = UndoHistory::<u64>::default();
    history.record(a);
    *history.open_group_mut().unwrap() = b;
    let failed = retry(&mut history, HistoryCommand::Undo,
        |g: &u64| -> (r: Result<(), ()>)
            requires *g == b,
            ensures r == Err(()),
        { Err(()) });
    assert(failed.is_err()) by {
        if let Ok(changed) = failed { assert(changed); }
    }
    assert(history.is_open() && history.entries()[0] == b);
    let ghost before = history;
    history.close_group();
    proof { closed_properties(before, history); }
    let ghost prior = history;
    roundtrip(&mut history,
        |g: &u64| -> (r: Result<(), ()>)
            requires *g == b,
            ensures r == Ok(()),
        { Ok(()) },
        |g: &u64| -> (r: Result<(), ()>)
            requires *g == b,
            ensures r == Ok(()),
        { Ok(()) });
    assert(history == prior);
    let undo = history.try_apply(HistoryCommand::Undo,
        |_: &u64| -> (r: Result<(), ()>) ensures r == Ok(()), { Ok(()) });
    assert(undo == Ok(true) && history.target(HistoryCommand::Redo).is_some());
    branch(&mut history, c);
    assert(history.entries() =~= seq![c]);
}
}
