use crate::{
    ApplyError, ApplyOutcome, DocumentOperation, NodeEdit, OperationId, TextEdit, TextOperation,
    TextReplica, document_log::Log, document_patch::initial, document_trace::{self, Reply, State, Trace, trace, valid},
    first_delivery::{at, hidden, project, projected, view}, first_insert::{write, written},
    first_projection::first, first_steps::{self, Output, change, refresh},
    rebuild::History, rebuild_initial, replay::issued, selective,
    undo_update::Stamp,
};
use std::collections::BTreeSet;
use vstd::{prelude::*, std_specs::btree::btree_set_wf};

verus! {
spec fn live(s: State, id: OperationId) -> bool {
    !s.1.undone.inactive(id)
}

spec fn observed(o: Output, text: Seq<char>, prior: bool, show: bool) -> bool {
    first_steps::valid(o.0, o.1, text, true, show) && change(o.2, text, prior, show)
}

#[verifier::opaque]
spec fn recorded(states: Seq<State>, trees: Seq<Output>, text: Seq<char>, id: OperationId) -> bool {
    &&& trees.len() == states.len() && states.len() > 0
    &&& forall|i: int| 0 <= i < states.len() ==>
        observed(#[trigger] trees[i], text, i > 0 && live(states[i-1], id), live(states[i], id))
}

proof fn append(
    states: Seq<State>, trees: Seq<Output>, text: Seq<char>, id: OperationId, next: State, o: Output,
)
    requires
        recorded(states, trees, text, id), observed(o, text, live(states.last(), id), live(next, id)),
    ensures recorded(states.push(next), trees.push(o), text, id),
{
    reveal(recorded);
    let ss = states.push(next);
    let ts = trees.push(o);
    assert forall|i: int| 0 <= i < ss.len() implies
        observed(#[trigger] ts[i], text, i > 0 && live(ss[i-1], id), live(ss[i], id)) by {
        if i == states.len() {
            assert(ss[i-1] == states.last() && ss[i] == next);
        } else {
            assert(ts[i] == trees[i]);
        }
    }
}

spec fn shown(xs: Seq<DocumentOperation>, replies: Seq<Reply>, id: OperationId, i: int) -> bool {
    !hidden(xs.take(i), replies.take(i), id)
}

spec fn correct(
    xs: Seq<DocumentOperation>, run: Trace, trees: Seq<Output>, id: OperationId, text: Seq<char>,
) -> bool {
    &&& trace(run.0[0], xs, run) && written(run.0[0], id, text) && run.1.len() == xs.len()
    &&& trees.len() == xs.len() + 1
    &&& forall|i: int| 0 <= i <= xs.len() ==>
        observed(#[trigger] trees[i], text, i > 0 && shown(xs, run.1, id, i-1), shown(xs, run.1, id, i))
}

proof fn conclude(
    xs: Seq<DocumentOperation>, run: Trace, trees: Seq<Output>, id: OperationId, text: Seq<char>,
)
    requires
        trace(run.0[0], xs, run), written(run.0[0], id, text), run.1.len() == xs.len(),
        recorded(run.0, trees, text, id),
    ensures correct(xs, run, trees, id, text),
{
    hide(hidden);
    hide(observed);
    reveal(recorded);
    assert forall|i: int| 0 <= i <= xs.len() implies
        observed(#[trigger] trees[i], text, i > 0 && shown(xs, run.1, id, i-1), shown(xs, run.1, id, i)) by {
        at(xs, run, id, text, i);
        if i > 0 { at(xs, run, id, text, i-1); }
    }
}

proof fn ready(
    xs: Seq<DocumentOperation>, run: Trace, index: &BTreeSet<Stamp>, id: OperationId, text: Seq<char>,
)
    requires
        trace(run.0[0], xs, run), written(run.0[0], id, text), initial(run.0[0].0.entries()[0], text),
        btree_set_wf(index), index@ == set![(id.sequence, id)],
    ensures first(&view(&run.0.last(), index), id, text, live(run.0.last(), id)),
{
    hide(hidden);
    let n = run.1.len() as int;
    project(xs, run, index, id, text, n);
    reveal(projected);
    assert(run.0[n] == run.0.last());
    assert(live(run.0[n], id) == !hidden(xs.take(n), run.1.take(n), id));
}

// Run the production visibility change and structural write successively.
// Each iteration consumes the projection and live bindings left by the last.
#[verifier::spinoff_prover]
fn run(
    mut s: State, requests: &[DocumentOperation], index: &BTreeSet<Stamp>,
    id: OperationId, Ghost(text): Ghost<Seq<char>>,
) -> (out: Ghost<(Trace, Seq<Output>)>)
    requires
        written(s, id, text), initial(s.0.entries()[0], text),
        btree_set_wf(index), index@ == set![(id.sequence, id)],
        0 < text.len() && 2 * text.len() <= usize::MAX,
        forall|i: int| 0 <= i < requests.len() ==> (#[trigger] requests@[i]).edit is SetUndone,
    ensures correct(requests@, out@.0, out@.1, id, text), out@.0.0[0] == s,
{
    let ghost start = s;
    let ghost mut states = seq![start];
    let ghost mut replies = Seq::<Reply>::empty();
    let (mut doc, mut ids, _, _) = rebuild_initial::initial();
    let h = History { log: &s.0, effects: &s.1, index };
    proof {
        assert(states[0] == start && valid(start));
        assert(trace(start, requests@, (states, replies)));
        ready(requests@, (states, replies), index, id, text);
        assert(h == view(&s, index));
        assert(live(s, id));
    }
    let first = refresh(&h, id, &mut doc, &mut ids, Ghost(text), Ghost(false), Ghost(false), Ghost(true));
    let ghost mut trees = seq![(doc, ids, first)];
    proof {
        reveal(recorded);
        assert(trees[0] == (doc, ids, first));
        assert(observed(trees[0], text, false, true));
        assert(recorded(states, trees, text, id));
    }
    let mut i = 0;
    while i < requests.len()
        invariant
            i <= requests.len(), replies.len() == i, states.last() == s,
            valid(s), written(start, id, text), initial(start.0.entries()[0], text),
            trace(start, requests@, (states, replies)),
            recorded(states, trees, text, id),
            first_steps::valid(doc, ids, text, true, live(s, id)),
            btree_set_wf(index), index@ == set![(id.sequence, id)],
            0 < text.len() && 2 * text.len() <= usize::MAX,
            forall|j: int| 0 <= j < requests.len() ==> (#[trigger] requests@[j]).edit is SetUndone,
        decreases requests.len() - i,
    {
        let ghost prior = live(s, id);
        let reply = selective::apply(&mut s.0, &mut s.1, &requests[i]);
        let h = History { log: &s.0, effects: &s.1, index };
        proof {
            assert(document_trace::step(states.last(), s, requests@[i as int], reply));
            document_trace::extend(start, requests@, states, replies, s, reply);
            let next = (states.push(s), replies.push(reply));
            ready(requests@, next, index, id, text);
            assert(h == view(&s, index));
        }
        let changes = refresh(&h, id, &mut doc, &mut ids, Ghost(text), Ghost(true), Ghost(prior), Ghost(live(s, id)));
        proof {
            append(states, trees, text, id, s, (doc, ids, changes));
            trees = trees.push((doc, ids, changes));
            states = states.push(s);
            replies = replies.push(reply);
        }
        i += 1;
    }
    proof { conclude(requests@, (states, replies), trees, id, text); }
    Ghost(((states, replies), trees))
}

fn execute<
    R: Fn(&Log, OperationId) -> Result<(), ApplyError> + Copy,
    V: Fn(&TextReplica, OperationId, &TextEdit) -> Result<(), ApplyError>,
    M: Fn(&NodeEdit) -> Result<(), ApplyError>,
    A: Fn(&mut TextReplica, &TextOperation) -> Result<ApplyOutcome, ApplyError>,
>(
    writer: [u8; 16], body: String, requests: &[DocumentOperation],
    reference: R, validate_existing: V, relocate: M, apply_existing: A,
) -> (out: Ghost<(Trace, Seq<Output>)>)
    requires 0 < body@.len() <= u32::MAX as int + 1, 2 * body@.len() <= usize::MAX,
        forall|i: int| 0 <= i < requests.len() ==> (#[trigger] requests@[i]).edit is SetUndone,
    ensures correct(requests@, out@.0, out@.1, issued(writer, 1), body@),
{
    let s = write(writer, body, reference, validate_existing, relocate, apply_existing);
    let (id, index) = crate::first_delivery::recorded(&s, Ghost(body@));
    run(s, requests, &index, id, Ghost(body@))
}
}
