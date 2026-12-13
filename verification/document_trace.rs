use crate::{ApplyError, ApplyOutcome, DocumentOperation, OperationId};
use crate::document_effects::{ready, result};
use crate::document_flags::aligned;
use crate::document_log::Log;
use crate::document_winners::{converge, same_writes};
use crate::selective::{apply, Effects};
use crate::targets::changes;
use vstd::prelude::*;

verus! {
pub(crate) type State = (Log, Effects);
pub(crate) type Reply = Result<ApplyOutcome, ApplyError>;
pub(crate) type Trace = (Seq<State>, Seq<Reply>);

pub(crate) open spec fn valid(s: State) -> bool {
    ready(&s.0, &s.1) && aligned(&s.0, &s.1)
}

// Only patch records determine which targets affect a given text node.
pub(crate) open spec fn patches(first: &Log, now: &Log) -> bool {
    forall|t: OperationId, node: OperationId|
        #[trigger] changes(now, t, node) == changes(first, t, node)
}

pub(crate) open spec fn step(a: State, b: State, op: DocumentOperation, reply: Reply) -> bool {
    &&& op.edit is SetUndone
    &&& result(&a.0, &a.1, &b.0, &b.1, op, reply)
    &&& reply != Ok(ApplyOutcome::Applied) ==> b == a
}

pub(crate) open spec fn trace(
    start: State, requests: Seq<DocumentOperation>, run: Trace,
) -> bool {
    let (states, replies) = run;
    &&& replies.len() <= requests.len()
    &&& states.len() == replies.len() + 1 && states[0] == start
    &&& forall|i: int| 0 <= i <= replies.len() ==> {
        let s = #[trigger] states[i];
        valid(s) && patches(&start.0, &s.0)
    }
    &&& forall|i: int| 0 <= i < replies.len() ==>
        step(states[i], states[i+1], requests[i], #[trigger] replies[i])
}

proof fn unchanged_patches(start: &Log, a: State, b: State, op: DocumentOperation, r: Reply)
    requires valid(a), valid(b), patches(start, &a.0), step(a, b, op, r),
    ensures patches(start, &b.0),
{
    if r == Ok(ApplyOutcome::Applied) {
        let xs = a.0.entries();
        let ys = b.0.entries();
        assert(ys.last().edit is SetUndone);
        assert(ys[xs.len() as int] == ys.last());
        assert(b.0.index()[op.id] == xs.len());
        assert forall|t: OperationId, node: OperationId| #[trigger] changes(&b.0, t, node)
            == changes(start, t, node) by {
            assert(changes(&a.0, t, node) == changes(start, t, node));
            if t == op.id {
                assert(ys[b.0.index()[t] as int] == ys.last());
            } else if a.0.index().contains_key(t) {
                let i = a.0.index()[t] as int;
                assert(i < xs.len());
                assert(ys[i] == xs[i]);
            }
        }
    }
}

pub(crate) proof fn extend(
    start: State, requests: Seq<DocumentOperation>, states: Seq<State>, replies: Seq<Reply>,
    b: State, r: Reply,
)
    requires
        trace(start, requests, (states, replies)), replies.len() < requests.len(), valid(b),
        step(states.last(), b, requests[replies.len() as int], r),
    ensures trace(start, requests, (states.push(b), replies.push(r))),
{
    let i = replies.len() as int;
    let next = states.push(b);
    let answers = replies.push(r);
    assert(states[i] == states.last());
    unchanged_patches(&start.0, states[i], b, requests[i], r);
    assert forall|j: int| 0 <= j <= answers.len() implies {
        let s = #[trigger] next[j];
        valid(s) && patches(&start.0, &s.0)
    } by {
        if j <= i { assert(next[j] == states[j]); }
    }
    assert forall|j: int| 0 <= j < answers.len() implies
        step(next[j], next[j+1], requests[j], #[trigger] answers[j]) by {
        if j < i { assert(step(states[j], states[j+1], requests[j], replies[j])); }
    }
}

pub(crate) fn run(
    log: &mut Log, s: &mut Effects, requests: &[DocumentOperation],
) -> (out: Ghost<Trace>)
    requires
        valid((*old(log), *old(s))),
        forall|i: int| 0 <= i < requests.len() ==> (#[trigger] requests@[i]).edit is SetUndone,
    ensures
        trace((*old(log), *old(s)), requests@, out@),
        out@.1.len() == requests.len(), out@.0.last() == (*final(log), *final(s)),
        valid((*final(log), *final(s))), patches(old(log), final(log)),
{
    let ghost start = (*log, *s);
    let ghost mut states = seq![start];
    let ghost mut replies: Seq<Reply> = seq![];
    let mut i = 0;
    while i < requests.len()
        invariant
            i <= requests.len(), replies.len() == i,
            start == (*old(log), *old(s)), states.last() == (*log, *s),
            valid((*log, *s)), patches(old(log), log),
            trace(start, requests@, (states, replies)),
            forall|j: int| 0 <= j < requests.len() ==> (#[trigger] requests@[j]).edit is SetUndone,
        decreases requests.len() - i,
    {
        let r = apply(log, s, &requests[i]);
        proof {
            let next = (*log, *s);
            assert(step(states.last(), next, requests@[i as int], r));
            extend(start, requests@, states, replies, next, r);
            states = states.push(next);
            replies = replies.push(r);
            assert(states[i+1] == next);
        }
        i += 1;
    }
    Ghost((states, replies))
}

pub(crate) proof fn prefix(start: State, requests: Seq<DocumentOperation>, run: Trace, n: int)
    requires trace(start, requests, run), 0 <= n <= run.1.len(),
    ensures trace(start, requests.take(n), (run.0.take(n+1), run.1.take(n))),
        run.0.take(n+1).last() == run.0[n],
{
    let states = run.0.take(n+1);
    let replies = run.1.take(n);
    assert(states[n] == run.0[n]);
    assert forall|j: int| 0 <= j <= n implies {
        let s = #[trigger] states[j];
        valid(s) && patches(&start.0, &s.0)
    } by {
        assert(states[j] == run.0[j]);
    }
    assert forall|j: int| 0 <= j < n implies
        step(states[j], states[j+1], requests.take(n)[j], #[trigger] replies[j]) by {
        assert(step(run.0[j], run.0[j+1], requests[j], run.1[j]));
    }
}

pub(crate) open spec fn agree(a: State, b: State) -> bool {
    &&& forall|t: OperationId| #[trigger] a.1.undone.latest(t) == b.1.undone.latest(t)
    &&& forall|t: OperationId, node: OperationId|
        #[trigger] changes(&a.0, t, node) && changes(&b.0, t, node) ==> {
            &&& a.1.texts@.contains_key(node) && b.1.texts@.contains_key(node)
            &&& a.1.texts@[node].state.undone_groups.latest(t) == a.1.undone.latest(t)
            &&& b.1.texts@[node].state.undone_groups.latest(t) == a.1.undone.latest(t)
        }
}

pub(crate) proof fn agreement(
    start: State, other: State, xs: Seq<DocumentOperation>, ys: Seq<DocumentOperation>,
    left: Trace, right: Trace,
)
    requires trace(start, xs, left), trace(other, ys, right),
        same_writes(&left.0.last().0, &right.0.last().0),
    ensures agree(left.0.last(), right.0.last()),
{
    let a = left.0.last();
    let b = right.0.last();
    assert(left.0[left.1.len() as int] == a);
    assert(right.0[right.1.len() as int] == b);
    converge(&a.0, &b.0, &a.1.undone, &b.1.undone);
}
}
