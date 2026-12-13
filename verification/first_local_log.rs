use crate::{
    ApplyOutcome, DocumentOperation, ElementId, FIRST_TEXT, OperationId, document_convergence,
    document_cycle::{applied, delivered}, document_effects::result, document_patch::initial,
    document_render::{origins, updated_step}, document_trace::{self, Reply, State, valid},
    first_cycle::{advance, display, seeded}, first_delivery::view, first_index::singleton,
    first_insert::written, first_projection::first, targets::changes, text_reads, undo_update::Stamp,
};
use std::collections::BTreeSet;
use vstd::{prelude::*, std_specs::btree::btree_set_wf};

verus! {
pub(crate) open spec fn ready(s: State, id: OperationId, text: Seq<char>, show: bool) -> bool {
    let xs = s.0.entries();
    &&& valid(s) && seeded(s, id, FIRST_TEXT, text)
    &&& origins(s) && changes(&s.0, id, FIRST_TEXT)
    &&& xs.len() > 0 && xs[0].id == id && initial(xs[0], text)
    &&& forall|i: int| 0 < i < xs.len() ==> (#[trigger] xs[i]).edit is SetUndone
    &&& show == !s.1.undone.inactive(id)
}

pub(crate) proof fn begin(s: State, id: OperationId, text: Seq<char>)
    requires written(s, id, text), initial(s.0.entries()[0], text),
    ensures ready(s, id, text, true),
{}

// The applied local reversal is also a one-step delivery trace. The trace
// preserves the origins of all text runs, including their deletion marks.
proof fn append(a: State, b: State)
    requires valid(a), valid(b), origins(a), updated_step(a, b),
    ensures
        origins(b), b.0.entries() == a.0.entries().push(b.0.entries().last()),
        b.0.entries().last().edit is SetUndone,
{
    let op = choose|op: DocumentOperation| op.edit is SetUndone
        && #[trigger] result(&a.0, &a.1, &b.0, &b.1, op, Ok(ApplyOutcome::Applied));
    let requests = seq![op];
    let states = seq![a];
    let replies = Seq::<Reply>::empty();
    let reply: Reply = Ok(ApplyOutcome::Applied);
    assert(states[0] == a && states.last() == a && requests[0] == op);
    assert(document_trace::trace(a, requests, (states, replies)));
    document_trace::extend(a, requests, states, replies, b, reply);
    let run = (states.push(b), replies.push(reply));
    document_convergence::prefix(a, requests, run, 1);
    assert(run.0[1] == b);
}

pub(crate) proof fn next(
    a: State, b: State, id: OperationId, text: Seq<char>, prior: bool,
    key: OperationId, deps: Seq<OperationId>,
)
    requires ready(a, id, text, prior), delivered(a, b, seq![id], key, prior, deps),
    ensures ready(b, id, text, !prior),
{
    applied(a, b, seq![id], key, prior, deps);
    append(a, b);
    advance(a, b, id, FIRST_TEXT, text);
    assert(changes(&b.0, id, FIRST_TEXT));
    assert(seq![id][0] == id);
    assert(seq![id].contains(id));
    assert(b.1.undone.inactive(id) == prior);
    let xs = a.0.entries();
    let ys = b.0.entries();
    assert(ys[0] == xs[0]);
    assert forall|i: int| 0 < i < ys.len() implies (#[trigger] ys[i]).edit is SetUndone by {
        if i < xs.len() { assert(ys[i] == xs[i]); }
        else { assert(ys[i] == ys.last()); }
    }
}

pub(crate) proof fn project(
    s: State, index: &BTreeSet<Stamp>, id: OperationId, text: Seq<char>, show: bool,
)
    requires
        ready(s, id, text, show),
        btree_set_wf(index), index@ == set![(id.sequence, id)],
    ensures
        first(&view(&s, index), id, text, show), text_reads::valid(&s.1.texts),
        show ==> s.1.texts@.contains_key(FIRST_TEXT)
            && s.1.texts@[FIRST_TEXT].visible_ids() == Seq::new(text.len(), |i: int|
                ElementId { insertion: id, character: i as u32 }),
{
    singleton(&s.0, id, text);
    text_reads::from_effects(&s.0, &s.1);
    display(s, id, FIRST_TEXT, text);
    assert(view(&s, index).linked());
}
}
