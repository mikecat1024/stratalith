use crate::{
    EditGroup, HistoryCommand, LamportClock, OperationId, Selection, UndoHistory,
    conversion_batch::{pair, submit}, edit_group::{extends, recorded},
    history_ids::{advance, ordered, unchanged}, history_trace::budget,
    local_history::{closed, closed_properties, returned},
    publication::{self, Record, State}, replay::{apply, issued}, text_step::EditStep,
};
use vstd::prelude::*;

verus! {
type Groups = UndoHistory<EditGroup>;

proof fn published(a: State, b: State, dispatch: Selection, xs: Seq<Record>, rs: Seq<State>)
    requires
        a.0.valid(), xs.len() == 2, xs[1].2 == None,
        xs[0].0.sequence == a.2.time() + 1, xs[1].0.sequence == a.2.time() + 2,
        xs[0].0.operation == 0, xs[1].0.operation == 0,
        publication::trace(a, dispatch, xs, rs), rs.last() == b,
    ensures
        recorded(a.0, rs[1].0, xs[0].0, dispatch, xs[0].1, xs[0].2),
        recorded(rs[1].0, b.0, xs[1].0, xs[0].1, xs[1].1, None),
        b.0.entries().drop_last() == rs[1].0.entries(),
        b.0.boundary() == rs[1].0.boundary() + 1,
        b.0.entries().last().operations@ == seq![xs[1].0],
        b.0.entries().last().before == xs[0].1,
        b.1 == xs[1].1, b.2.time() == a.2.time() + 2,
        ordered(a.0, a.2.time()) ==> ordered(b.0, b.2.time()),
{
    hide(ordered);
    assert(publication::edge(rs, dispatch, xs, 0));
    assert(publication::edge(rs, dispatch, xs, 1));
    assert(rs[2] == b);
    let typed = rs[1].0;
    assert(!extends(typed, xs[0].1, None));
    assert(typed.entries().take(typed.boundary() as int) =~= typed.entries());
    if ordered(a.0, a.2.time()) {
        advance(a.0, typed, a.2.time(), xs[0].0, dispatch, xs[0].1, xs[0].2);
        advance(typed, b.0, rs[1].2.time(), xs[1].0, xs[0].1, xs[1].1, None);
    }
}

// Local history after two accepted steps. The acknowledgements check the
// exact replay requests. Replica acceptance and document effects are separate.
#[verifier::spinoff_prover]
pub(crate) fn cycle(
    h: &mut Groups, sel: &mut Selection, clock: &mut LamportClock, writer: [u8; 16],
    dispatch: Selection, steps: &[EditStep], middle: Selection, converted: Selection,
) -> (run: Ghost<(Groups, Groups, Groups, Selection)>)
    requires
        old(h).valid(), budget(*old(h), 2), old(clock).time() + 4 <= u64::MAX,
        steps.len() == 2, steps@[1].typing_at == None,
    ensures
        recorded(*old(h), run@.0, issued(writer, old(clock).time() + 1),
            dispatch, middle, steps@[0].typing_at),
        run@.0.entries().last().before == if extends(*old(h), dispatch, steps@[0].typing_at) {
            old(h).entries().last().before
        } else { dispatch },
        recorded(run@.0, run@.1, issued(writer, old(clock).time() + 2), middle, converted, None),
        run@.1.entries().drop_last() == run@.0.entries(),
        run@.1.entries().last().operations@ == seq![issued(writer, old(clock).time() + 2)],
        run@.2.entries() == run@.1.entries(), run@.2.boundary() == run@.0.boundary(),
        !run@.2.is_open(), run@.3 == middle, *final(sel) == converted,
        closed(run@.1, *final(h)), final(h).valid(), !final(h).is_open(),
        final(h).target(HistoryCommand::Redo).is_none(),
        final(clock).time() == old(clock).time() + 4,
        ordered(*old(h), old(clock).time()) ==> ordered(*final(h), final(clock).time()),
{
    hide(ordered);
    let ghost prior = (*h, *sel, *clock);
    let ghost t = clock.time();
    let answer = submit(h, sel, clock, writer, dispatch, steps, middle, Ok(converted));
    assert(answer.is_ok());
    let ghost records = pair(writer, t, steps@[0].typing_at, middle, converted);
    let ghost conversion = issued(writer, t + 2);
    let ghost saved = *h;
    let ghost time = clock.time();
    let ghost rs = choose|rs: Seq<State>| #[trigger] publication::trace(prior, dispatch, records, rs)
        && rs.last() == (saved, *sel, *clock);
    let ghost typed = rs[1].0;
    proof {
        published(prior, (saved, *sel, *clock), dispatch, records, rs);
        assert(saved.entries()[typed.boundary() as int] == saved.entries().last());
        assert(saved.target(HistoryCommand::Undo) == Some((typed.boundary(), typed.boundary())));
    }
    let undo = |xs: &Vec<OperationId>, key: OperationId, flag: bool, _: &mut ()| -> (r: Result<(), ()>)
        requires xs@ == seq![conversion], key == issued(writer, t + 3), flag,
        ensures r == Ok(()), { Ok(()) };
    let first = apply(h, sel, clock, writer, HistoryCommand::Undo, (), &mut (), undo);
    assert(first == Ok(true));
    let ghost restored = *sel;
    let ghost undone = *h;
    assert(restored == middle);
    assert(undone.target(HistoryCommand::Redo) == Some((typed.boundary(), saved.boundary())));
    let redo = |xs: &Vec<OperationId>, key: OperationId, flag: bool, _: &mut ()| -> (r: Result<(), ()>)
        requires xs@ == seq![conversion], key == issued(writer, t + 4), !flag,
        ensures r == Ok(()), { Ok(()) };
    let second = apply(h, sel, clock, writer, HistoryCommand::Redo, (), &mut (), redo);
    assert(second == Ok(true));
    proof {
        returned(saved, undone, *h);
        closed_properties(saved, *h);
        if ordered(prior.0, t) { unchanged(saved, *h, time, clock.time()); }
    }
    Ghost((typed, saved, undone, restored))
}
}
