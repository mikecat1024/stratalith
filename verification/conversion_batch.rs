use crate::{
    Document, EditGroup, LamportClock, OperationId, Selection, UndoHistory,
    history_trace::budget, publication::{self, Record}, replay::issued,
    step_batch::{self, Frame, edge, trace, wrote}, submission::{self, matched}, text_step::EditStep,
};
use vstd::prelude::*;

verus! {
pub(crate) open spec fn pair(
    writer: [u8; 16], time: u64, at: Option<u128>, middle: Selection, converted: Selection,
) -> Seq<Record> {
    seq![(issued(writer, time + 1), middle, at), (issued(writer, time + 2), converted, None)]
}

// Only the external step responses are supplied. The previous document,
// accumulated records and stopping point come from the production loop.
fn collect(
    steps: &[EditStep], ids: &[OperationId], records: &mut Vec<Record>,
    middle: Selection, second: Result<Selection, ()>,
) -> (r: Result<(), ()>)
    requires steps.len() == 2, ids.len() == 2, old(records)@.len() == 0,
    ensures
        r.is_ok() == second.is_ok(),
        final(records)@.len() == if r.is_ok() { 2nat } else { 1nat },
        final(records)@[0] == (ids@[0], middle, steps@[0].typing_at),
        r.is_ok() ==> matched(steps@, ids@, final(records)@)
            && final(records)@[1].1 == second.unwrap(),
{
    let ack = |_: &mut (), previous: Option<(&Document, ())>, _: OperationId, _: &EditStep|
        -> (out: Result<(Selection, ()), ()>)
        ensures out == if previous.is_none() { Ok((middle, ())) } else {
            match second { Ok(s) => Ok((s, ())), Err(()) => Err(()) }
        },
    {
        if previous.is_none() { Ok((middle, ())) } else { Ok((second?, ())) }
    };
    let mut state = ();
    let answer = step_batch::apply(&mut state, steps, ids, records, ack);
    proof {
        let xs = records@;
        if let Err(e) = answer { assert(e == ()); }
        let path = choose|path: Seq<Frame<'_, (), ()>>|
            #[trigger] trace(ack, (), state, steps@, ids@, xs, path, answer);
        assert(trace(ack, (), state, steps@, ids@, xs, path, answer));
        assert(step_batch::prefix(ack, (), steps@, ids@, xs, path));
        assert forall|j: int| 0 <= j < xs.len() implies
            edge(ack, #[trigger] path[j], path[j + 1], ids@[j], steps@[j], xs[j]) by {
            assert(edge(ack, path[j], path[j + 1], ids@[j], steps@[j], xs[j]));
        }
        if xs.len() == 0 {
            assert(path.last() == ((), None));
            assert(wrote(ack, path.last(), ids@[0], steps@[0], state, Err(())));
            assert(false);
        }
        assert(edge(ack, path[0], path[1], ids@[0], steps@[0], xs[0]));
        assert(xs[0].1 == middle);
        if answer.is_ok() {
            assert(edge(ack, path[1], path[2], ids@[1], steps@[1], xs[1]));
            assert(second == Ok(xs[1].1));
        } else {
            assert(path.last() == path[1]);
            assert(wrote(ack, path[1], ids@[1], steps@[1], state, Err(())));
            assert(second.is_err());
        }
    }
    answer
}

// Conversion may fail after the first record was produced privately. This
// theorem concerns local publication given the two external responses.
#[verifier::spinoff_prover]
pub(crate) fn submit(
    h: &mut UndoHistory<EditGroup>, sel: &mut Selection, clock: &mut LamportClock,
    writer: [u8; 16], dispatch: Selection, steps: &[EditStep],
    middle: Selection, second: Result<Selection, ()>,
) -> (r: Result<(), ()>)
    requires
        old(h).valid(), budget(*old(h), 2), old(clock).time() + 2 <= u64::MAX,
        steps.len() == 2, steps@[1].typing_at == None,
    ensures
        r.is_ok() == second.is_ok(),
        r.is_err() ==> *final(h) == *old(h) && *final(sel) == *old(sel)
            && *final(clock) == *old(clock),
        r.is_ok() ==> publication::outcome(
            (*old(h), *old(sel), *old(clock)), (*final(h), *final(sel), *final(clock)), dispatch,
            pair(writer, old(clock).time(), steps@[0].typing_at, middle, second.unwrap()), true),
{
    let ghost a = (*h, *sel, *clock);
    let write = |ss: &[EditStep], ids: &[OperationId], compound: bool, records: &mut Vec<Record>|
        -> (out: Result<(), ()>)
        requires ss.len() == 2, ids.len() == 2, compound, old(records)@.len() == 0,
        ensures
            out.is_ok() == second.is_ok(),
            final(records)@.len() == if out.is_ok() { 2nat } else { 1nat },
            final(records)@[0].1 == middle,
            out.is_ok() ==> matched(ss@, ids@, final(records)@)
                && final(records)@[1].1 == second.unwrap(),
    { collect(ss, ids, records, middle, second) };
    assert(submission::ready(steps, writer, clock.time(), write));
    let result = submission::submit(h, sel, clock, writer, dispatch, steps, (), write);
    proof {
        let b = (*h, *sel, *clock);
        let (ids, records) = choose|ids: &[OperationId], records: &mut Vec<Record>| {
            &&& submission::reserved(writer, a.2.time(), 2, ids@) && records@.len() == 0
            &&& #[trigger] write.ensures((steps, ids, true, records), result)
            &&& if result.is_ok() {
                matched(steps@, ids@, final(records)@)
                    && submission::accepted(a, b, dispatch, final(records)@)
            } else { b == a }
        };
        if result.is_ok() {
            let xs = final(records)@;
            assert(xs[0].0 == ids@[0] && xs[1].0 == ids@[1]);
            assert(xs =~= pair(writer, a.2.time(), steps@[0].typing_at, middle, second.unwrap()));
            assert(publication::outcome(a, b, dispatch, xs, true));
        }
    }
    result
}
}
