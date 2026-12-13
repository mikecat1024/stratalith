use crate::{
    EditGroup, HistoryCommand, LamportClock, OperationId, Selection, UndoHistory,
    edit_group::{extends, owned_history, record, recorded, recorded_owned, room},
    endpoint::SessionId, issue, local_history::{closed, closed_properties, returned},
    replay::{apply, issued}, session_selection::owned,
};
use vstd::prelude::*;

verus! {
type Groups = UndoHistory<EditGroup>;

spec fn targets(h: Groups, dispatch: Selection, at: Option<u128>, id: OperationId) -> Seq<OperationId> {
    if extends(h, dispatch, at) {
        h.entries().last().operations@.push(id)
    } else {
        seq![id]
    }
}

#[verifier::prophetic]
spec fn accepts<E, F: FnOnce(&Vec<OperationId>, OperationId, bool, &mut ()) -> Result<(), E>>(
    f: F, ids: Seq<OperationId>, id: OperationId, undo: bool,
) -> bool {
    &&& forall|v: Vec<OperationId>, state: &mut ()| v@ == ids ==> #[trigger] f.requires((&v, id, undo, state))
    &&& forall|v: Vec<OperationId>, state: &mut (), r: Result<(), E>| v@ == ids
        && #[trigger] f.ensures((&v, id, undo, state), r) ==> r == Ok(())
}

// The dispatch selection may differ from the current selection. The unit
// of reversal is the whole typing group, including all earlier keystrokes.
fn cycle<E, U: FnOnce(&Vec<OperationId>, OperationId, bool, &mut ()) -> Result<(), E>,
    R: FnOnce(&Vec<OperationId>, OperationId, bool, &mut ()) -> Result<(), E>>(
    history: &mut Groups, selection: &mut Selection, clock: &mut LamportClock,
    session: SessionId, writer: [u8; 16], dispatch: Selection, after: Selection,
    at: Option<u128>, exhausted: (E, E), undo: U, redo: R,
) -> (run: Ghost<(Groups, Selection, Groups)>)
    requires
        owned_history(*old(history), session), owned(*old(selection), session),
        owned(dispatch, session), owned(after, session),
        room(*old(history), dispatch, at), old(clock).time() + 3 <= u64::MAX,
        accepts(undo, targets(*old(history), dispatch, at, issued(writer, old(clock).time() + 1)),
            issued(writer, old(clock).time() + 2), true),
        accepts(redo, targets(*old(history), dispatch, at, issued(writer, old(clock).time() + 1)),
            issued(writer, old(clock).time() + 3), false),
    ensures
        recorded(*old(history), run@.0, issued(writer, old(clock).time() + 1), dispatch, after, at),
        owned_history(run@.0, session), owned_history(run@.2, session),
        owned(run@.1, session), run@.1 == if extends(*old(history), dispatch, at) {
            old(history).entries().last().before
        } else { dispatch },
        run@.2.entries() == run@.0.entries(), run@.2.boundary() + 1 == run@.0.boundary(),
        !run@.2.is_open(), closed(run@.0, *final(history)),
        owned_history(*final(history), session), *final(selection) == after,
        final(history).target(HistoryCommand::Redo).is_none(),
        final(clock).time() == old(clock).time() + 3,
{
    let id = issue::next(writer, clock).unwrap();
    assert(id == issued(writer, old(clock).time() + 1));
    record(history, selection, clock, id, dispatch, after, at);
    let ghost saved = *history;
    proof {
        recorded_owned(*old(history), saved, id, dispatch, after, at, session);
        assert(saved.entries()[saved.boundary()-1].operations@ ==
            targets(*old(history), dispatch, at, id));
    }
    let first = apply(history, selection, clock, writer, HistoryCommand::Undo, exhausted.0, &mut (), undo);
    assert(first == Ok(true));
    let ghost restored = *selection;
    let ghost middle = *history;
    assert(owned(restored, session));
    let second = apply(history, selection, clock, writer, HistoryCommand::Redo, exhausted.1, &mut (), redo);
    assert(second == Ok(true));
    proof {
        returned(saved, middle, *history);
        closed_properties(saved, *history);
    }
    Ghost((saved, restored, middle))
}

fn witness(writer: [u8; 16], start: Selection, middle: Selection, end: Selection, session: SessionId)
    requires owned(start, session), owned(middle, session), owned(end, session),
{
    let mut h = Groups::default();
    let mut s = start;
    let mut clock = LamportClock::default();
    let id = issue::next(writer, &clock).unwrap();
    let ghost empty = h;
    record(&mut h, &mut s, &mut clock, id, start, middle, Some(0));
    proof { recorded_owned(empty, h, id, start, middle, Some(0), session); }
    let ghost initial = h;
    let u = |_: &Vec<OperationId>, _: OperationId, _: bool, _: &mut ()| -> (r: Result<(), ()>)
        ensures r == Ok(()), { Ok(()) };
    let r = |_: &Vec<OperationId>, _: OperationId, _: bool, _: &mut ()| -> (r: Result<(), ()>)
        ensures r == Ok(()), { Ok(()) };
    let run = cycle(&mut h, &mut s, &mut clock, session, writer, middle, end, Some(500_000_000),
        ((), ()), u, r);
    assert(extends(initial, middle, Some(500_000_000)));
    assert(run@.1 == start && s == end);
    assert(h.boundary() == 1 && h.entries().last().operations@ == seq![id, issued(writer, 2)]) by {
        closed_properties(run@.0, h);
        assert(initial.entries().last().operations@.push(issued(writer, 2)) =~= seq![id, issued(writer, 2)]);
    }
}
}
