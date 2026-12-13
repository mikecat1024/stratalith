use crate::{
    BlockSpan, first_map::transport, first_saved::fits_text,
    first_tracked::{within, follows, observe, stored, Saved},
    ApplyError, ApplyOutcome, DocumentOperation, NodeEdit, OperationId, TextEdit, TextOperation,
    TextReplica, document_log::Log, document_patch::initial, document_trace::{self, Reply, State, Trace, trace, valid},
    first_delivery::{at, hidden, project, projected, view}, first_insert::{write, written},
    first_group, first_projection::first, first_steps::{self, Output, change, refresh},
    head_delivery, head_log, heads::{self, Heads},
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

proof fn visibility(
    xs: Seq<DocumentOperation>, run: Trace, id: OperationId, text: Seq<char>, i: int,
)
    requires trace(run.0[0], xs, run), written(run.0[0], id, text), 0 <= i <= run.1.len(),
    ensures live(run.0[i], id) == shown(xs, run.1, id, i),
{
    hide(trace);
    hide(written);
    hide(hidden);
    hide(crate::first_cycle::seeded);
    hide(crate::first_replay::displayed);
    at(xs, run, id, text, i);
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
    hide(live);
    hide(shown);
    hide(written);
    hide(valid);
    hide(document_trace::patches);
    hide(document_trace::step);
    reveal(recorded);
    assert forall|i: int| 0 <= i <= xs.len() implies
        observed(#[trigger] trees[i], text, i > 0 && shown(xs, run.1, id, i-1), shown(xs, run.1, id, i)) by {
        visibility(xs, run, id, text, i);
        if i > 0 { visibility(xs, run, id, text, i-1); }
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

#[verifier::opaque]
spec fn positions(states: Seq<State>, spans: Seq<BlockSpan>, text: Seq<char>, id: OperationId) -> bool {
    &&& spans.len() == states.len() && spans.len() > 0
    &&& within(spans[0], text, live(states[0], id))
    &&& forall|i: int| 0 < i < states.len() ==>
        follows(spans[i-1], #[trigger] spans[i], text, live(states[i-1], id), live(states[i], id))
}

proof fn advance(
    states: Seq<State>, spans: Seq<BlockSpan>, text: Seq<char>, id: OperationId, next: State, span: BlockSpan,
)
    requires
        positions(states, spans, text, id),
        follows(spans.last(), span, text, live(states.last(), id), live(next, id)),
    ensures positions(states.push(next), spans.push(span), text, id),
{
    reveal(positions);
    let ss = states.push(next);
    let ps = spans.push(span);
    assert forall|i: int| 0 < i < ss.len() implies
        follows(ps[i-1], #[trigger] ps[i], text, live(ss[i-1], id), live(ss[i], id)) by {
        if i == states.len() {
            assert(ss[i-1] == states.last() && ps[i-1] == spans.last());
        } else { assert(ps[i] == spans[i]); }
    }
}

#[verifier::opaque]
spec fn frontiers(states: Seq<State>, replies: Seq<Reply>, hs: Seq<Heads>) -> bool {
    &&& hs.len() == states.len() == replies.len()+1
    &&& forall|i: int| 0 <= i < states.len() ==>
        #[trigger] head_log::indexed(&hs[i], states[i].0.entries())
    &&& forall|i: int| 0 <= i < replies.len() ==> {
        let r = #[trigger] replies[i];
        &&& r.is_err() ==> hs[i+1] == hs[i]
        &&& r != Ok(ApplyOutcome::Applied) ==> hs[i+1]@ == hs[i]@
    }
}

proof fn extend_heads(
    states: Seq<State>, replies: Seq<Reply>, hs: Seq<Heads>, s: State, reply: Reply, h: Heads,
)
    requires
        frontiers(states, replies, hs), head_log::indexed(&h, s.0.entries()),
        reply.is_err() ==> h == hs.last(),
        reply != Ok(ApplyOutcome::Applied) ==> h@ == hs.last()@,
    ensures frontiers(states.push(s), replies.push(reply), hs.push(h)),
{
    hide(head_log::indexed);
    reveal(frontiers);
    let ss = states.push(s);
    let rs = replies.push(reply);
    let next = hs.push(h);
    assert forall|i: int| 0 <= i < ss.len() implies
        #[trigger] head_log::indexed(&next[i], ss[i].0.entries()) by {
        if i < states.len() {
            assert(next[i] == hs[i] && ss[i] == states[i]);
        }
    }
    assert forall|i: int| 0 <= i < rs.len() implies {
        let r = #[trigger] rs[i];
        &&& r.is_err() ==> next[i+1] == next[i]
        &&& r != Ok(ApplyOutcome::Applied) ==> next[i+1]@ == next[i]@
    } by {
        if i < replies.len() {
            assert(rs[i] == replies[i] && next[i] == hs[i] && next[i+1] == hs[i+1]);
        } else {
            assert(rs[i] == reply && next[i] == hs.last() && next[i+1] == h);
        }
    }
}

type Record = (Trace, Seq<Output>, Seq<BlockSpan>, Seq<Heads>);
type Answer = (Ghost<Record>, BlockSpan, Option<Saved>, Vec<OperationId>);

spec fn complete(
    xs: Seq<DocumentOperation>, id: OperationId, text: Seq<char>, span: BlockSpan, save: bool, out: Answer,
) -> bool {
    let (run, trees, spans, hs) = out.0@;
    &&& correct(xs, run, trees, id, text)
    &&& frontiers(run.0, run.1, hs)
    &&& heads::dependency_list(&hs.last(), out.3@)
    &&& head_delivery::exact(run.0.last().0.entries(), out.3@)
    &&& spans.len() == xs.len()+1 && spans[0] == span && out.1 == spans.last()
    &&& within(spans[0], text, true)
    &&& forall|i: int| 0 < i <= xs.len() ==>
        follows(spans[i-1], #[trigger] spans[i], text, shown(xs, run.1, id, i-1), shown(xs, run.1, id, i))
    &&& stored(trees.last().0.document, out.1, save, out.2)
}

proof fn tracked(xs: Seq<DocumentOperation>, id: OperationId, text: Seq<char>, run: Trace, spans: Seq<BlockSpan>)
    requires
        trace(run.0[0], xs, run), written(run.0[0], id, text), run.1.len() == xs.len(),
        positions(run.0, spans, text, id),
    ensures
        spans.len() == xs.len()+1,
        forall|i: int| 0 < i <= xs.len() ==>
            follows(spans[i-1], #[trigger] spans[i], text, shown(xs, run.1, id, i-1), shown(xs, run.1, id, i)),
{
    hide(hidden);
    hide(follows);
    hide(live);
    hide(shown);
    hide(written);
    hide(valid);
    hide(document_trace::patches);
    hide(document_trace::step);
    reveal(positions);
    assert forall|i: int| 0 < i <= xs.len() implies
        follows(spans[i-1], #[trigger] spans[i], text, shown(xs, run.1, id, i-1), shown(xs, run.1, id, i)) by {
        visibility(xs, run, id, text, i);
        visibility(xs, run, id, text, i-1);
    }
}

// Establish the empty delivery prefix directly from the admitted patch.
#[verifier::spinoff_prover]
fn start_log(
    s: &State, id: OperationId, Ghost(xs): Ghost<Seq<DocumentOperation>>, Ghost(text): Ghost<Seq<char>>,
) -> (h: Heads)
    requires written(*s, id, text), id.sequence == 1, id.operation == 0,
    ensures
        valid(*s), live(*s, id), head_log::indexed(&h, s.0.entries()),
        trace(*s, xs, (seq![*s], seq![])),
{
    hide(head_log::indexed);
    hide(valid);
    hide(document_trace::step);
    hide(crate::first_cycle::seeded);
    hide(crate::document_render::origins);
    assert(valid(*s));
    let h = first_group::initial(s, id, heads::empty());
    assert(seq![*s][0] == *s);
    h
}

// Keep the writer table tied to the exact state transition that accepted
// or rejected this delivery, before refreshing the visible projection.
fn deliver(s: &mut State, heads: &mut Heads, op: &DocumentOperation) -> (reply: Reply)
    requires
        valid(*old(s)), head_log::indexed(old(heads), old(s).0.entries()), op.edit is SetUndone,
    ensures
        valid(*final(s)), document_trace::step(*old(s), *final(s), *op, reply),
        head_log::indexed(final(heads), final(s).0.entries()),
        reply.is_err() ==> *final(heads) == *old(heads),
        reply != Ok(ApplyOutcome::Applied) ==> final(heads)@ == old(heads)@,
{
    hide(head_log::indexed);
    hide(heads::updated);
    let reply = selective::apply(&mut s.0, &mut s.1, op);
    assert(document_trace::step(*old(s), *s, *op, reply));
    head_delivery::observe(heads, op, &reply, Ghost(*old(s)), Ghost(*s));
    reply
}

// Run the production visibility change and structural write successively.
// Each iteration consumes the projection and live bindings left by the last.
#[verifier::spinoff_prover]
fn run(
    mut s: State, requests: &[DocumentOperation], index: &BTreeSet<Stamp>,
    id: OperationId, Ghost(text): Ghost<Seq<char>>, initial_span: BlockSpan, save: bool,
) -> (out: Answer)
    requires
        written(s, id, text), initial(s.0.entries()[0], text), id.sequence == 1, id.operation == 0,
        btree_set_wf(index), index@ == set![(id.sequence, id)],
        0 < text.len() && 2 * text.len() <= usize::MAX,
        forall|i: int| 0 <= i < requests.len() ==> (#[trigger] requests@[i]).edit is SetUndone,
        within(initial_span, text, true), save ==> fits_text(text),
    ensures complete(requests@, id, text, initial_span, save, out), out.0@.0.0[0] == s,
{
    hide(head_log::indexed);
    hide(head_delivery::exact);
    hide(heads::dependency_list);
    hide(written);
    hide(valid);
    hide(document_trace::step);
    hide(trace);
    hide(live);
    hide(initial);
    hide(first);
    hide(change);
    hide(crate::first_applied::installed);
    hide(crate::projection_trace::consistent);
    hide(crate::visible_install::aligned);
    hide(correct);
    hide(stored);
    let ghost start = s;
    let ghost mut states = seq![start];
    let ghost mut replies = Seq::<Reply>::empty();
    let mut heads = start_log(&s, id, Ghost(requests@), Ghost(text));
    let ghost mut hs = seq![heads];
    proof {
        reveal(frontiers);
        assert(hs[0] == heads && states[0] == s);
        assert(frontiers(states, replies, hs));
    }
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
    let mut span = initial_span;
    let ghost mut spans = seq![initial_span];
    proof {
        reveal(positions);
        assert(spans[0] == initial_span);
        assert(positions(states, spans, text, id));
    }
    let mut i = 0;
    while i < requests.len()
        invariant
            i <= requests.len(), replies.len() == i, states.last() == s,
            states.len() == i + 1, states[0] == start,
            valid(s), written(start, id, text), initial(start.0.entries()[0], text),
            trace(start, requests@, (states, replies)),
            frontiers(states, replies, hs), hs.last() == heads,
            head_log::indexed(&heads, s.0.entries()),
            recorded(states, trees, text, id),
            trees.len() == states.len(), trees.last().0 == doc && trees.last().1 == ids,
            positions(states, spans, text, id), spans.len() == states.len(), spans[0] == initial_span,
            spans.last() == span, within(span, text, live(s, id)), within(initial_span, text, true),
            save ==> fits_text(text),
            first_steps::valid(doc, ids, text, true, live(s, id)),
            btree_set_wf(index), index@ == set![(id.sequence, id)],
            0 < text.len() && 2 * text.len() <= usize::MAX,
            forall|j: int| 0 <= j < requests.len() ==> (#[trigger] requests@[j]).edit is SetUndone,
        decreases requests.len() - i,
    {
        let ghost prior = live(s, id);
        let reply = deliver(&mut s, &mut heads, &requests[i]);
        let h = History { log: &s.0, effects: &s.1, index };
        proof {
            assert(document_trace::step(states.last(), s, requests@[i as int], reply));
            document_trace::extend(start, requests@, states, replies, s, reply);
            let next = (states.push(s), replies.push(reply));
            ready(requests@, next, index, id, text);
            assert(h == view(&s, index));
            extend_heads(states, replies, hs, s, reply, heads);
            hs = hs.push(heads);
        }
        let changes = refresh(&h, id, &mut doc, &mut ids, Ghost(text), Ghost(true), Ghost(prior), Ghost(live(s, id)));
        span = transport(&changes, Ghost(text), Ghost(prior), Ghost(live(s, id)), span);
        proof {
            advance(states, spans, text, id, s, span);
            spans = spans.push(span);
            append(states, trees, text, id, s, (doc, ids, changes));
            trees = trees.push((doc, ids, changes));
            states = states.push(s);
            replies = replies.push(reply);
        }
        i += 1;
    }
    let saved = observe(&doc, &ids, Ghost(text), Ghost(live(s, id)), span, save);
    let deps = head_delivery::dependencies(&heads, Ghost(s.0.entries()));
    proof {
        conclude(requests@, (states, replies), trees, id, text);
        tracked(requests@, id, text, (states, replies), spans);
    }
    (Ghost(((states, replies), trees, spans, hs)), span, saved, deps)
}

fn execute<
    R: Fn(&Log, OperationId) -> Result<(), ApplyError> + Copy,
    V: Fn(&TextReplica, OperationId, &TextEdit) -> Result<(), ApplyError>,
    M: Fn(&NodeEdit) -> Result<(), ApplyError>,
    A: Fn(&mut TextReplica, &TextOperation) -> Result<ApplyOutcome, ApplyError>,
>(
    writer: [u8; 16], body: String, requests: &[DocumentOperation], span: BlockSpan, save: bool,
    reference: R, validate_existing: V, relocate: M, apply_existing: A,
) -> (out: Answer)
    requires 0 < body@.len() <= u32::MAX as int + 1, 2 * body@.len() <= usize::MAX,
        forall|i: int| 0 <= i < requests.len() ==> (#[trigger] requests@[i]).edit is SetUndone,
        within(span, body@, true), save ==> fits_text(body@),
    ensures complete(requests@, issued(writer, 1), body@, span, save, out),
{
    let s = write(writer, body, reference, validate_existing, relocate, apply_existing);
    let (id, index) = crate::first_delivery::recorded(&s, Ghost(body@));
    run(s, requests, &index, id, Ghost(body@), span, save)
}
}
