use crate::{ApplyOutcome, DocumentOperation, EditGroup, HistoryCommand, LamportClock, OperationId, Selection, UndoHistory};
use crate::{document_effects::result, document_local::{linked, known, publish}, document_trace::{patches, valid, State}};
use crate::{local_history::{closed, moved, returned, closed_properties}, replay::{self, issued}, selective};
use crate::document_render::{origins, restored, same_text, updated_step};
use vstd::prelude::*;

verus! {
pub(crate) type Groups = UndoHistory<EditGroup>;

pub(crate) open spec fn delivered(
    a: State, b: State, ids: Seq<OperationId>, id: OperationId, undo: bool, deps: Seq<OperationId>,
) -> bool {
    &&& linked(b, ids, id.sequence)
    &&& patches(&a.0, &b.0)
    &&& forall|k: OperationId| #[trigger] b.1.undone.inactive(k) ==
        if ids.contains(k) { undo } else { a.1.undone.inactive(k) }
    &&& forall|k: OperationId| #[trigger] b.0.index().contains_key(k) == (a.0.index().contains_key(k) || k == id)
    &&& exists|op: DocumentOperation| op.id == id && op.dependencies@ == deps
        && (op.edit matches crate::DocumentEdit::SetUndone { targets, undone } && targets@ == ids && undone == undo)
        && #[trigger] result(&a.0, &a.1, &b.0, &b.1, op, Ok(ApplyOutcome::Applied))
}

// The history layer only observes success or failure. Retain the exact
// replica result, including duplicate delivery and the first invalid ID.
pub(crate) type Failure = Option<crate::ApplyError>;

pub(crate) open spec fn sent(
    a: State, b: State, ids: Seq<OperationId>, id: OperationId, undo: bool,
    deps: Seq<OperationId>, reply: Result<(), Failure>,
) -> bool {
    exists|op: DocumentOperation, outcome: crate::document_trace::Reply| {
        &&& op.id == id && op.dependencies@ == deps
        &&& op.edit matches crate::DocumentEdit::SetUndone { targets, undone } && targets@ == ids && undone == undo
        &&& #[trigger] result(&a.0, &a.1, &b.0, &b.1, op, outcome)
        &&& reply == match outcome { Ok(_) => Ok(()), Err(e) => Err(Some(e)) }
    }
}

// Use the production replay and the document log transition. The caller
// supplies the heads. Projection and handle resolution are separate.
pub(crate) fn attempt(
    h: &mut Groups, selection: &mut Selection, clock: &mut LamportClock, state: &mut State,
    writer: [u8; 16], command: HistoryCommand, deps: Vec<OperationId>,
) -> (r: Result<bool, Failure>)
    requires old(h).valid(), valid(*old(state)),
    ensures
        final(h).valid(), final(h).entries() == old(h).entries(), valid(*final(state)),
        r != Ok(true) ==> *final(h) == *old(h) && *final(selection) == *old(selection)
            && *final(clock) == *old(clock) && *final(state) == *old(state),
        match old(h).target(command) {
            None => r == Ok(false),
            Some((i, j)) => if old(clock).time() == u64::MAX { r == Err(None) } else {
                let g = old(h).entries()[i as int];
                let key = issued(writer, old(clock).time()+1);
                &&& sent(*old(state), *final(state), g.operations@, key, command is Undo, deps@,
                    match r { Ok(_) => Ok(()), Err(e) => Err(e) })
                &&& r != Ok(false)
                &&& r == Ok(true) ==> {
                    &&& moved(*old(h), *final(h), j) && final(h).boundary() == j
                    &&& !final(h).is_open()
                    &&& final(clock).time() == old(clock).time()+1
                    &&& *final(selection) == if command is Undo { g.before } else { g.after }
                }
            },
        },
{
    let update = |ids: &Vec<OperationId>, key: OperationId, flag: bool, s: &mut State| -> (out: Result<(), Failure>)
        requires valid(*old(s)),
        ensures valid(*final(s)), out.is_err() ==> *final(s) == *old(s),
            sent(*old(s), *final(s), ids@, key, flag, deps@, out),
    {
        let op = DocumentOperation::reversal(key, deps, ids, flag);
        let r = selective::apply(&mut s.0, &mut s.1, &op);
        proof {
            assert(result(&old(s).0, &old(s).1, &s.0, &s.1, op, r));
        }
        match r { Ok(_) => Ok(()), Err(e) => Err(Some(e)) }
    };
    replay::apply(h, selection, clock, writer, command, None, state, update)
}

proof fn accepted(
    a: State, b: State, ids: Seq<OperationId>, id: OperationId, undo: bool,
    deps: Seq<OperationId>, reply: Result<(), Failure>, time: u64,
)
    requires linked(a, ids, time), known(a, deps), valid(b), id.operation == 0, id.sequence == time+1,
        sent(a, b, ids, id, undo, deps, reply),
    ensures reply == Ok(()), delivered(a, b, ids, id, undo, deps),
{
    let (op, r) = choose|op: DocumentOperation, outcome: crate::document_trace::Reply| {
        &&& op.id == id && op.dependencies@ == deps
        &&& op.edit matches crate::DocumentEdit::SetUndone { targets, undone } && targets@ == ids && undone == undo
        &&& #[trigger] result(&a.0, &a.1, &b.0, &b.1, op, outcome)
        &&& reply == match outcome { Ok(_) => Ok(()), Err(e) => Err(Some(e)) }
    };
    publish(a, b, op, r, time, ids, undo);
    assert(result(&a.0, &a.1, &b.0, &b.1, op, Ok(ApplyOutcome::Applied)));
}

pub(crate) fn replay_group(
    h: &mut Groups, selection: &mut Selection, clock: &mut LamportClock, state: &mut State,
    writer: [u8; 16], command: HistoryCommand, deps: Vec<OperationId>,
    at: Ghost<(usize, usize)>,
)
    requires
        old(h).valid(), old(h).target(command) == Some(at@), old(clock).time() < u64::MAX,
        linked(*old(state), old(h).entries()[at@.0 as int].operations@, old(clock).time()),
        known(*old(state), deps@),
    ensures
        final(h).valid(), final(h).entries() == old(h).entries(),
        moved(*old(h), *final(h), at@.1), final(h).boundary() == at@.1, !final(h).is_open(),
        final(clock).time() == old(clock).time()+1,
        ({
            let g = old(h).entries()[at@.0 as int];
            &&& *final(selection) == if command is Undo { g.before } else { g.after }
            &&& delivered(*old(state), *final(state), g.operations@,
                issued(writer, old(clock).time()+1), command is Undo, deps@)
        }),
{
    let ghost before = *state;
    let ghost time = clock.time();
    let ghost g = h.entries()[at@.0 as int];
    let ghost id = issued(writer, time+1);
    let answer = attempt(h, selection, clock, state, writer, command, deps);
    proof {
        let reply = if answer.is_ok() { Ok(()) } else { Err(answer.unwrap_err()) };
        accepted(before, *state, g.operations@, id, command is Undo, deps@, reply, time);
        assert(answer == Ok(true));
    }
}

pub(crate) proof fn applied(a: State, b: State, ids: Seq<OperationId>, id: OperationId, flag: bool, deps: Seq<OperationId>)
    requires delivered(a, b, ids, id, flag, deps),
    ensures updated_step(a, b), b.0.entries().len() == a.0.entries().len()+1,
{
    let op = choose|op: DocumentOperation| op.id == id && op.dependencies@ == deps
        && (op.edit matches crate::DocumentEdit::SetUndone { targets, undone } && targets@ == ids && undone == flag)
        && #[trigger] result(&a.0, &a.1, &b.0, &b.1, op, Ok(ApplyOutcome::Applied));
    assert(op.edit is SetUndone);
}

// A group's final selection and active patches describe the state immediately
// after editing. Redo restores those observations, with two newer log records.
pub(crate) fn cycle(
    h: &mut Groups, selection: &mut Selection, clock: &mut LamportClock, state: &mut State,
    writer: [u8; 16], undo_deps: Vec<OperationId>, redo_deps: Vec<OperationId>,
) -> (out: Ghost<(Selection, Groups, State)>)
    requires
        old(h).valid(), 0 < old(h).boundary(), old(clock).time()+2 <= u64::MAX,
        origins(*old(state)), known(*old(state), undo_deps@),
        forall|j: int| 0 <= j < redo_deps@.len() ==>
            old(state).0.index().contains_key(#[trigger] redo_deps@[j]) ||
            redo_deps@[j] == issued(writer, old(clock).time()+1),
        ({
            let g = old(h).entries()[old(h).boundary()-1];
            &&& *old(selection) == g.after && g.operations@.len() > 0
            &&& linked(*old(state), g.operations@, old(clock).time())
            &&& forall|k: OperationId| #[trigger] g.operations@.contains(k) ==> !old(state).1.undone.inactive(k)
        }),
    ensures
        closed(*old(h), *final(h)), final(h).valid(), final(h).boundary() == old(h).boundary(),
        *final(selection) == *old(selection), final(clock).time() == old(clock).time()+2,
        final(state).0.entries().len() == old(state).0.entries().len()+2,
        same_text(*old(state), *final(state)),
        forall|k: OperationId| #[trigger] final(state).1.undone.inactive(k) == old(state).1.undone.inactive(k),
        ({
            let g = old(h).entries()[old(h).boundary()-1];
            &&& out@.0 == g.before && out@.1.boundary()+1 == old(h).boundary()
            &&& delivered(*old(state), out@.2, g.operations@, issued(writer, old(clock).time()+1), true, undo_deps@)
            &&& delivered(out@.2, *final(state), g.operations@, issued(writer, old(clock).time()+2), false, redo_deps@)
        }),
{
    let ghost initial = *state;
    let ghost n = h.boundary();
    let ghost i = (n-1) as usize;
    let ghost ids = h.entries()[i as int].operations@;
    let ghost time = clock.time();
    let ghost u = issued(writer, time+1);
    let ghost r = issued(writer, time+2);
    replay_group(h, selection, clock, state, writer, HistoryCommand::Undo, undo_deps, Ghost((i, i)));
    let ghost undone = (*selection, *h, *state);
    proof {
        assert(h.target(HistoryCommand::Redo) == Some((i, n)));
        assert forall|j: int| 0 <= j < redo_deps@.len() implies
            state.0.index().contains_key(#[trigger] redo_deps@[j]) by {}
    }
    replay_group(h, selection, clock, state, writer, HistoryCommand::Redo, redo_deps, Ghost((i, n)));
    proof {
        returned(*old(h), undone.1, *h);
        closed_properties(*old(h), *h);
        applied(initial, undone.2, ids, u, true, undo_deps@);
        applied(undone.2, *state, ids, r, false, redo_deps@);
        assert forall|k: OperationId| #[trigger] state.1.undone.inactive(k) == initial.1.undone.inactive(k) by {
            if !ids.contains(k) { assert(undone.2.1.undone.inactive(k) == initial.1.undone.inactive(k)); }
        }
        assert forall|k: OperationId, node: OperationId| #[trigger] crate::targets::changes(&state.0, k, node)
            == crate::targets::changes(&initial.0, k, node) by {
            assert(crate::targets::changes(&undone.2.0, k, node) == crate::targets::changes(&initial.0, k, node));
        }
        restored(initial, undone.2, *state);
    }
    Ghost(undone)
}
}
