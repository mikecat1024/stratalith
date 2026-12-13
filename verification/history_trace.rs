// Compose the local publications performed by the editor. An Edit event
// supplies the selection from an accepted patch. A Remote event describes
// a newly applied operation. The replica's acceptance is a separate obligation.
use crate::{
    EditGroup, HistoryCommand, LamportClock, OperationId, PositionError, Selection, UndoHistory,
    edit_group::{extends, owned_history, record, recorded, recorded_owned, remote_applied, room},
    endpoint::SessionId, history_ids::{advance, ordered, unchanged}, issue,
    local_history::{closed, closed_properties, moved}, replay::{apply, issued},
    session_selection::owned,
};
use vstd::prelude::*;

verus! {
type Groups = UndoHistory<EditGroup>;
type State = (Groups, Selection, LamportClock);

#[derive(Clone, Copy)]
enum Action {
    Select(Selection),
    Edit(Selection, Selection, Option<u128>),
    Remote(Selection, u64),
    Replay(HistoryCommand),
}

enum ResultAt {
    Selection(Result<(), PositionError>),
    Edit(Option<OperationId>),
    Remote,
    Replay(Result<bool, ()>),
}

spec fn valid_input(a: Action, session: SessionId) -> bool {
    match a {
        Action::Edit(before, after, _) => owned(before, session) && owned(after, session),
        Action::Remote(s, _) => owned(s, session),
        _ => true,
    }
}

spec fn valid(s: State, session: SessionId) -> bool {
    owned_history(s.0, session) && owned(s.1, session) && ordered(s.0, s.2.time())
}

// Bound both levels of the history vectors independently. Each request
// grows at most one level by one, even if a redo suffix is discarded.
pub(crate) open spec fn budget(h: Groups, left: int) -> bool {
    &&& h.entries().len() + left <= usize::MAX
    &&& forall|i: int| 0 <= i < h.entries().len() ==>
        (#[trigger] h.entries()[i]).operations@.len() + left <= usize::MAX
}

pub(crate) proof fn capacity(h: Groups, left: int, before: Selection, at: Option<u128>)
    requires h.valid(), left > 0, budget(h, left),
    ensures room(h, before, at),
{
    if extends(h, before, at) { assert(h.entries()[h.entries().len()-1] == h.entries().last()); }
}

pub(crate) proof fn appended(h: Groups, n: Groups, id: OperationId, before: Selection, after: Selection,
    at: Option<u128>, left: int)
    requires h.valid(), left > 0, budget(h, left), recorded(h, n, id, before, after, at),
    ensures budget(n, left-1),
{
    let xs = h.entries();
    let ys = n.entries();
    assert forall|i: int| 0 <= i < ys.len() implies
        (#[trigger] ys[i]).operations@.len() + left-1 <= usize::MAX by {
        if i < ys.len()-1 {
            assert(ys[i] == ys.drop_last()[i]);
            if extends(h, before, at) { assert(xs.drop_last()[i] == xs[i]); }
            else { assert(xs.take(h.boundary() as int)[i] == xs[i]); }
        } else if extends(h, before, at) {
            assert(xs[xs.len()-1] == xs.last());
        }
    }
}

#[verifier::prophetic]
spec fn callable<F: FnOnce(&Vec<OperationId>, OperationId, bool, &mut ()) -> Result<(), ()>>(f: F) -> bool {
    forall|v: Vec<OperationId>, id: OperationId, undo: bool, state: &mut ()|
        v@.len() > 0 && id.sequence > 0 && id.operation == 0 ==>
            #[trigger] f.requires((&v, id, undo, state))
}

#[verifier::prophetic]
spec fn transition<F: FnOnce(&Vec<OperationId>, OperationId, bool, &mut ()) -> Result<(), ()>>(
    s: State, n: State, session: SessionId, writer: [u8; 16], a: Action, result: ResultAt, send: F,
) -> bool {
    let (h, current, clock) = s;
    let (next, selected, time) = n;
    let id = issued(writer, clock.time()+1);
    match (a, result) {
        (Action::Select(p), ResultAt::Selection(r)) => {
            if !owned(p, session) { r == Err(PositionError::ForeignEndpoint) && n == s }
            else {
                &&& r == Ok(()) && selected == p && time == clock
                &&& if p == current { next == h } else { closed(h, next) }
            }
        },
        (Action::Edit(before, after, at), ResultAt::Edit(out)) => {
            if clock.time() == u64::MAX { out.is_none() && n == s }
            else {
                &&& out == Some(id) && time.time() == clock.time()+1 && selected == after
                &&& recorded(h, next, id, before, after, at)
            }
        },
        (Action::Remote(p, stamp), ResultAt::Remote) => {
            &&& selected == p && closed(h, next)
            &&& time.time() == if stamp > clock.time() { stamp } else { clock.time() }
        },
        (Action::Replay(cmd), ResultAt::Replay(r)) => match h.target(cmd) {
            None => r == Ok(false) && n == s,
            Some((i, j)) => {
                let g = h.entries()[i as int];
                if clock.time() == u64::MAX { r.is_err() && n == s }
                else if r == Ok(true) {
                    &&& exists|t: &mut ()| #[trigger] send.ensures((&g.operations, id, cmd is Undo, t), Ok(()))
                    &&& moved(h, next, j) && time.time() == clock.time()+1
                    &&& selected == if cmd is Undo { g.before } else { g.after }
                } else { r.is_err() && n == s && (exists|t: &mut ()| #[trigger] send.ensures((&g.operations, id, cmd is Undo, t), Err(()))) }
            },
        },
        _ => false,
    }
}

fn step<F: FnOnce(&Vec<OperationId>, OperationId, bool, &mut ()) -> Result<(), ()>>(
    h: &mut Groups, s: &mut Selection, clock: &mut LamportClock, session: SessionId,
    writer: [u8; 16], a: Action, send: F, left: Ghost<int>,
) -> (r: ResultAt)
    requires
        valid((*old(h), *old(s), *old(clock)), session), valid_input(a, session), callable(send),
        left@ > 0, budget(*old(h), left@),
    ensures
        valid((*final(h), *final(s), *final(clock)), session), budget(*final(h), left@-1),
        old(clock).time() <= final(clock).time(),
        transition((*old(h), *old(s), *old(clock)), (*final(h), *final(s), *final(clock)),
            session, writer, a, r, send),
{
    let ghost prev = *h;
    let ghost t = clock.time();
    let r = match a {
        Action::Edit(before, after, at) => {
            let Some(id) = issue::next(writer, clock) else { return ResultAt::Edit(None); };
            proof { capacity(*h, left@, before, at); }
            record(h, s, clock, id, before, after, at);
            proof {
                recorded_owned(prev, *h, id, before, after, at, session);
                advance(prev, *h, t, id, before, after, at);
                appended(prev, *h, id, before, after, at, left@);
            }
            return ResultAt::Edit(Some(id));
        },
        Action::Select(p) => {
            let answer = s.install(session, p, h);
            proof {
                if answer.is_ok() {
                    assert(answer.unwrap() == ());
                    assert(answer == Ok(()));
                }
                assert(transition((prev, *old(s), *old(clock)), (*h, *s, *clock),
                    session, writer, a, ResultAt::Selection(answer), send));
            }
            ResultAt::Selection(answer)
        },
        Action::Remote(p, stamp) => {
            remote_applied(h, s, clock, p, stamp);
            proof { closed_properties(prev, *h); }
            ResultAt::Remote
        },
        Action::Replay(cmd) => {
            proof {
                if let Some((i, _)) = h.target(cmd) {
                    assert(h.entries()[i as int].operations@.len() > 0);
                }
            }
            let answer = apply(h, s, clock, writer, cmd, (), &mut (), send);
            proof {
                if let Err(e) = answer { assert(e == ()); }
                assert(transition((prev, *old(s), *old(clock)), (*h, *s, *clock),
                    session, writer, a, ResultAt::Replay(answer), send));
            }
            ResultAt::Replay(answer)
        },
    };
    proof { unchanged(prev, *h, t, clock.time()); }
    r
}

type Trace = (Seq<State>, Seq<ResultAt>);

#[verifier::prophetic]
spec fn trace<F: FnOnce(&Vec<OperationId>, OperationId, bool, &mut ()) -> Result<(), ()>>(
    start: State, session: SessionId, writer: [u8; 16], requests: Seq<Action>, run: Trace, send: F,
) -> bool {
    let (states, replies) = run;
    &&& states.len() == replies.len() + 1 && states[0] == start
    &&& forall|i: int| 0 <= i <= replies.len() ==> valid(#[trigger] states[i], session)
    &&& forall|i: int| 0 <= i < replies.len() ==>
        (#[trigger] states[i]).2.time() <= states[i+1].2.time()
    &&& forall|i: int| 0 <= i < replies.len() ==>
        transition(states[i], states[i+1], session, writer, requests[i], #[trigger] replies[i], send)
}

fn run<F: FnOnce(&Vec<OperationId>, OperationId, bool, &mut ()) -> Result<(), ()> + Copy>(
    h: &mut Groups, s: &mut Selection, clock: &mut LamportClock, session: SessionId,
    writer: [u8; 16], requests: &[Action], send: F,
) -> (out: Ghost<Trace>)
    requires
        valid((*old(h), *old(s), *old(clock)), session), budget(*old(h), requests.len() as int),
        forall|i: int| 0 <= i < requests.len() ==> valid_input(#[trigger] requests@[i], session),
        callable(send),
    ensures
        trace((*old(h), *old(s), *old(clock)), session, writer, requests@, out@, send),
        out@.1.len() == requests.len(), out@.0.last() == (*final(h), *final(s), *final(clock)),
        valid((*final(h), *final(s), *final(clock)), session),
{
    // The loop composes the step contract without reopening individual callback obligations.
    hide(transition);
    hide(callable);
    hide(valid);
    let ghost initial = (*h, *s, *clock);
    let ghost mut states = seq![initial];
    let ghost mut replies: Seq<ResultAt> = seq![];
    let mut i = 0;
    while i < requests.len()
        invariant
            i <= requests.len(), replies.len() == i, budget(*h, requests.len()-i),
            initial == (*old(h), *old(s), *old(clock)),
            forall|j: int| 0 <= j < requests.len() ==> valid_input(#[trigger] requests@[j], session),
            callable(send), trace(initial, session, writer, requests@, (states, replies), send),
            states.last() == (*h, *s, *clock), valid((*h, *s, *clock), session),
        decreases requests.len()-i,
    {
        let answer = step(h, s, clock, session, writer, requests[i], send, Ghost(requests.len()-i));
        proof {
            assert(states[i as int] == states.last());
            let next = states.push((*h, *s, *clock));
            let results = replies.push(answer);
            assert forall|j: int| 0 <= j <= results.len() implies valid(#[trigger] next[j], session) by {
                if j <= i { assert(valid(states[j], session)); }
            }
            assert forall|j: int| 0 <= j < results.len() implies
                (#[trigger] next[j]).2.time() <= next[j+1].2.time() by {
                if j < i { assert(states[j].2.time() <= states[j+1].2.time()); }
            }
            assert forall|j: int| 0 <= j < results.len() implies
                transition(next[j], next[j+1], session, writer, requests@[j], #[trigger] results[j], send) by {
                if j < i {
                    assert(transition(states[j], states[j+1], session, writer, requests@[j], replies[j], send));
                }
            }
            assert(next.len() == results.len() + 1);
            assert(next[0] == initial);
            assert(trace(initial, session, writer, requests@, (next, results), send));
            states = next;
            replies = results;
        }
        i += 1;
    }
    Ghost((states, replies))
}

fn fresh<F: FnOnce(&Vec<OperationId>, OperationId, bool, &mut ()) -> Result<(), ()> + Copy>(
    session: SessionId, writer: [u8; 16], initial: Selection, seed: u64,
    requests: &[Action], send: F,
) -> (out: Ghost<Trace>)
    requires
        owned(initial, session), callable(send),
        forall|i: int| 0 <= i < requests.len() ==> valid_input(#[trigger] requests@[i], session),
    ensures
        out@.0[0].0.entries() == seq![], out@.0[0].1 == initial, out@.0[0].2.time() == seed,
        out@.1.len() == requests.len(), trace(out@.0[0], session, writer, requests@, out@, send),
{
    let mut h = Groups::default();
    let mut clock = LamportClock::default();
    clock.observe(seed);
    let mut s = initial;
    run(&mut h, &mut s, &mut clock, session, writer, requests, send)
}
}
