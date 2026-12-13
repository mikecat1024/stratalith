use super::{
    EditGroup, LamportClock, OperationId, Selection, UndoHistory, issue,
    publication::{self, Record},
};
#[cfg(not(verus_keep_ghost))]
use super::EditStep;
#[cfg(verus_keep_ghost)]
use crate::{
    endpoint::SessionId, history_trace::budget, publication::{State, trace},
    publication_order::{ordered_prefixes, valid}, replay::issued, session_selection::owned,
    text_step::EditStep,
};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {
pub(crate) open spec fn matched(
    steps: Seq<EditStep>, ids: Seq<OperationId>, xs: Seq<Record>,
) -> bool {
    &&& xs.len() == steps.len() && ids.len() == steps.len()
    &&& forall|i: int| 0 <= i < steps.len() ==>
        (#[trigger] xs[i]).0 == ids[i] && xs[i].2 == steps[i].typing_at
}

pub(crate) open spec fn reserved(
    writer: [u8; 16], time: u64, count: int, ids: Seq<OperationId>,
) -> bool {
    &&& time + count <= u64::MAX && ids.len() == count
    &&& forall|i: int| 0 <= i < count ==> #[trigger] ids[i] == issued(writer, time + 1 + i)
}

#[verifier::prophetic]
pub(crate) open spec fn ready<E, F: FnOnce(&[EditStep], &[OperationId], bool, &mut Vec<Record>) -> Result<(), E>>(
    steps: &[EditStep], writer: [u8; 16], time: u64, write: F,
) -> bool {
    let compound = steps.len() > 1;
    &&& forall|ids: &[OperationId], records: &mut Vec<Record>|
        reserved(writer, time, steps.len() as int, ids@) && records@.len() == 0 ==>
            #[trigger] write.requires((steps, ids, compound, records))
    &&& forall|ids: &[OperationId], records: &mut Vec<Record>|
        reserved(writer, time, steps.len() as int, ids@) && records@.len() == 0
        && #[trigger] write.ensures((steps, ids, compound, records), Ok(()))
        ==> matched(steps@, ids@, final(records)@)
}

pub(crate) open spec fn accepted(
    a: State, b: State, dispatch: Selection, xs: Seq<Record>,
) -> bool {
    exists|rs: Seq<State>| {
        &&& #[trigger] trace(a, dispatch, xs, rs) && rs.last() == b
        &&& forall|session: SessionId|
            valid(a, session) && owned(dispatch, session)
            && (forall|j: int| 0 <= j < xs.len() ==> owned((#[trigger] xs[j]).1, session))
            ==> forall|i: int| 0 <= i < rs.len() ==>
                valid(#[trigger] rs[i], session) && rs[i].2.time() == a.2.time() + i
    }
}

proof fn ordered(
    a: State, b: State, dispatch: Selection, writer: [u8; 16],
    steps: Seq<EditStep>, ids: Seq<OperationId>, xs: Seq<Record>,
)
    requires
        reserved(writer, a.2.time(), steps.len() as int, ids), matched(steps, ids, xs),
        publication::outcome(a, b, dispatch, xs, true),
    ensures accepted(a, b, dispatch, xs),
{
    let rs = choose|rs: Seq<State>| #[trigger] trace(a, dispatch, xs, rs) && rs.last() == b;
    assert forall|session: SessionId|
        valid(a, session) && owned(dispatch, session)
        && (forall|j: int| 0 <= j < xs.len() ==> owned((#[trigger] xs[j]).1, session))
        implies forall|i: int| 0 <= i < rs.len() ==>
            valid(#[trigger] rs[i], session) && rs[i].2.time() == a.2.time() + i by {
        assert forall|j: int| 0 <= j < xs.len() implies owned((#[trigger] xs[j]).1, session)
            && xs[j].0 == issued(writer, a.2.time() + 1 + j)
            && a.2.time() + 1 + j <= u64::MAX by {
            assert(xs[j].0 == ids[j]);
        }
        ordered_prefixes(a, dispatch, xs, rs, session, writer);
    }
}

#[verifier::prophetic]
pub(crate) open spec fn submitted<E, F: FnOnce(&[EditStep], &[OperationId], bool, &mut Vec<Record>) -> Result<(), E>>(
    a: State, b: State, writer: [u8; 16], dispatch: Selection, steps: &[EditStep],
    exhausted: E, write: F, r: Result<(), E>,
) -> bool {
    let compound = steps.len() > 1;
    if steps.len() == 0 {
        b == a && r == Ok(())
    } else if a.2.time() + steps.len() > u64::MAX {
        b == a && r == Err(exhausted)
    } else {
        exists|ids: &[OperationId], records: &mut Vec<Record>| {
            &&& reserved(writer, a.2.time(), steps.len() as int, ids@) && records@.len() == 0
            &&& #[trigger] write.ensures((steps, ids, compound, records), r)
            &&& if r.is_ok() {
                matched(steps@, ids@, final(records)@)
                    && accepted(a, b, dispatch, final(records)@)
            } else { b == a }
        }
    }
}
}

// Reserve for the final command, after shortcut expansion. The transaction
// writes into a private list so a later error can discard earlier records.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        0 < steps.len() && old(clock).time() + steps.len() <= u64::MAX ==>
            old(h).valid() && budget(*old(h), steps.len() as int)
            && ready(steps, writer, old(clock).time(), write),
    ensures
        submitted((*old(h), *old(sel), *old(clock)), (*final(h), *final(sel), *final(clock)),
            writer, dispatch, steps, exhausted, write, r),
        r.is_err() || steps.len() == 0 ==> *final(h) == *old(h)
            && *final(sel) == *old(sel) && *final(clock) == *old(clock),
))]
pub(super) fn submit<E, F: FnOnce(&[EditStep], &[OperationId], bool, &mut Vec<Record>) -> Result<(), E>>(
    h: &mut UndoHistory<EditGroup>,
    sel: &mut Selection,
    clock: &mut LamportClock,
    writer: [u8; 16],
    dispatch: Selection,
    steps: &[EditStep],
    exhausted: E,
    write: F,
) -> Result<(), E> {
    if steps.is_empty() {
        return Ok(());
    }
    let Some(ids) = issue::for_steps(writer, clock, steps) else {
        return Err(exhausted);
    };
    let mut records = Vec::with_capacity(steps.len());
    #[cfg(verus_keep_ghost)]
    proof! { assert(reserved(writer, clock.time(), steps.len() as int, ids@)); }
    let result = write(steps, &ids, steps.len() > 1, &mut records);
    #[cfg(verus_keep_ghost)]
    proof! {
        if let Ok(unit) = result {
            assert(unit == ());
            assert(result == Ok(()));
            assert(matched(steps@, ids@, records@));
        }
    }
    let answer = publication::finish(h, sel, clock, dispatch, &records, result);
    #[cfg(verus_keep_ghost)]
    proof! {
        if answer.is_ok() {
            ordered((*old(h), *old(sel), *old(clock)), (*h, *sel, *clock),
                dispatch, writer, steps@, ids@, records@);
        }
    }
    answer
}
