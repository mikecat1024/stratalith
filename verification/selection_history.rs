use crate::{
    PositionError, boundary::HistoryCommand, endpoint::SessionId,
    local_history::{UndoHistory, closed, closed_properties},
    session_selection::{Selection, owned},
};
use vstd::prelude::*;

verus! {
type State<G> = (Selection, UndoHistory<G>);
type Reply = Result<(), PositionError>;

// Index -1 denotes the initial selection. No later request in the prefix
// belongs to this session.
spec fn latest(
    initial: Selection, session: SessionId, requests: Seq<Selection>, n: int,
    index: int, current: Selection,
) -> bool {
    &&& -1 <= index < n
    &&& if index == -1 { current == initial }
        else { owned(requests[index], session) && current == requests[index] }
    &&& forall|i: int| index < i < n ==> !owned(#[trigger] requests[i], session)
}

// Compare each accepted request with the initial value. Returning to the
// initial selection after moving away cannot reopen the typing group.
spec fn stationary(
    initial: Selection, session: SessionId, requests: Seq<Selection>, n: int,
) -> bool {
    forall|i: int| 0 <= i < n && owned(#[trigger] requests[i], session)
        ==> requests[i] == initial
}

spec fn prefix<G>(
    initial: State<G>, session: SessionId, requests: Seq<Selection>, n: int, state: State<G>,
) -> bool {
    let (current, history) = state;
    let (first, before) = initial;
    &&& owned(current, session)
    &&& exists|i: int| #[trigger] latest(first, session, requests, n, i, current)
    &&& history.valid()
    &&& history.entries() == before.entries()
    &&& history.boundary() == before.boundary()
    &&& history.target(HistoryCommand::Undo) == before.target(HistoryCommand::Undo)
    &&& history.target(HistoryCommand::Redo) == before.target(HistoryCommand::Redo)
    &&& if stationary(first, session, requests, n) {
        current == first && history == before
    } else {
        closed(before, history) && !history.is_open()
    }
}

spec fn response<G>(
    session: SessionId, request: Selection, prior: State<G>, state: State<G>, result: Reply,
) -> bool {
    if owned(request, session) {
        &&& result == Ok(())
        &&& state.0 == request
        &&& if prior.0 == request { state == prior } else { closed(prior.1, state.1) }
    } else {
        result == Err(PositionError::ForeignEndpoint) && state == prior
    }
}

proof fn advance<G>(
    initial: State<G>, session: SessionId, requests: Seq<Selection>, n: int,
    prior: State<G>, state: State<G>, result: Reply,
)
    requires
        0 <= n < requests.len(), prefix(initial, session, requests, n, prior),
        response(session, requests[n], prior, state, result),
    ensures prefix(initial, session, requests, n+1, state),
{
    let first = initial.0;
    let accepted = owned(requests[n], session);
    if accepted {
        assert(latest(first, session, requests, n+1, n, state.0));
    } else {
        let i = choose|i: int| #[trigger] latest(first, session, requests, n, i, prior.0);
        assert(latest(first, session, requests, n+1, i, state.0));
    }
    assert(stationary(first, session, requests, n+1) ==
        (stationary(first, session, requests, n) && (!accepted || requests[n] == first)));
    if state.0 != prior.0 {
        closed_properties(prior.1, state.1);
    }
    if !stationary(first, session, requests, n) {
        assert(state.1 == prior.1);
    }
}

// The trace records the concrete result of every install and the full
// selection and history before the first call and after each subsequent call.
type Trace<G> = (Seq<State<G>>, Seq<Reply>);

spec fn trace<G>(
    initial: State<G>, session: SessionId, requests: Seq<Selection>, run: Trace<G>,
) -> bool {
    let (states, replies) = run;
    &&& states.len() == replies.len() + 1
    &&& states[0] == initial
    &&& forall|i: int| 0 <= i <= replies.len() ==>
        #[trigger] prefix(initial, session, requests, i, states[i])
    &&& forall|i: int| 0 <= i < replies.len() ==>
        #[trigger] response(session, requests[i], states[i], states[i+1], replies[i])
}

fn install_all<G>(
    current: &mut Selection, session: SessionId, history: &mut UndoHistory<G>, requests: &[Selection],
) -> (run: Ghost<Trace<G>>)
    requires owned(*old(current), session), old(history).valid(),
    ensures
        run@.1.len() == requests.len(),
        trace((*old(current), *old(history)), session, requests@, run@),
        run@.0.last() == (*final(current), *final(history)),
        prefix((*old(current), *old(history)), session, requests@, requests.len() as int,
            (*final(current), *final(history))),
{
    let ghost initial = (*current, *history);
    let ghost mut states = seq![initial];
    let ghost mut replies: Seq<Reply> = seq![];
    proof {
        assert(latest(initial.0, session, requests@, 0, -1, initial.0));
        assert(prefix(initial, session, requests@, 0, initial));
    }
    let mut i = 0;
    while i < requests.len()
        invariant
            i <= requests.len(), replies.len() == i,
            initial == (*old(current), *old(history)),
            trace(initial, session, requests@, (states, replies)),
            states.last() == (*current, *history),
            prefix(initial, session, requests@, i as int, (*current, *history)),
        decreases requests.len() - i,
    {
        let ghost prior = (*current, *history);
        let result = current.install(session, requests[i], history);
        proof {
            let state = (*current, *history);
            if result.is_ok() {
                assert(result.unwrap() == ());
                assert(result == Ok(()));
            }
            assert(response(session, requests@[i as int], prior, state, result));
            advance(initial, session, requests@, i as int, prior, state, result);
            let next = states.push(state);
            let answers = replies.push(result);
            assert forall|j: int| 0 <= j <= answers.len() implies
                #[trigger] prefix(initial, session, requests@, j, next[j]) by {
                if j <= i { assert(prefix(initial, session, requests@, j, states[j])); }
            }
            assert forall|j: int| 0 <= j < answers.len() implies
                #[trigger] response(session, requests@[j], next[j], next[j+1], answers[j]) by {
                if j < i {
                    assert(response(session, requests@[j], states[j], states[j+1], replies[j]));
                }
            }
            states = next;
            replies = answers;
        }
        i += 1;
    }
    Ghost((states, replies))
}
}
