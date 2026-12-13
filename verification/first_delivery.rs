use crate::{ApplyError, ApplyOutcome, DocumentOperation, NodeEdit, OperationId, FIRST_TEXT};
use crate::{TextEdit, TextOperation, TextReplica, document_log::Log, replay::issued};
use crate::{document_delivery::{accepted, exact}, document_trace::{self, Reply, State, Trace, trace, valid}};
use crate::{document_winners as winners, first_cycle, first_insert::{read, write, written}, first_replay::displayed};
use crate::{undo_order::{later, pair}, undo_update::Write};
use crate::{
    document_patch::initial, first_index, first_projection, first_refresh,
    rebuild::History, replay_layout::structural_index, undo_update::Stamp,
};
use std::collections::BTreeSet;
use vstd::{prelude::*, std_specs::btree::btree_set_wf};

verus! {
// The most recent accepted request for this ID decides visibility.
// Timestamps include the writer tie break and need not follow delivery order.
pub(crate) open spec fn greatest(xs: Seq<DocumentOperation>, replies: Seq<Reply>, id: OperationId, w: Write) -> bool {
    &&& accepted(xs, replies, id, w)
    &&& forall|v: Write| #[trigger] accepted(xs, replies, id, v) ==> !later(v.0, w.0)
}

pub(crate) open spec fn hidden(xs: Seq<DocumentOperation>, replies: Seq<Reply>, id: OperationId) -> bool {
    exists|w: Write| #[trigger] greatest(xs, replies, id, w) && w.1
}

proof fn decision(start: State, xs: Seq<DocumentOperation>, run: Trace, id: OperationId)
    requires trace(start, xs, run), start.0.entries().len() == 1, start.0.entries()[0].edit is Patch,
    ensures hidden(xs, run.1, id) == run.0.last().1.undone.inactive(id),
{
    exact(start, xs, run);
    let end = run.0.last();
    let best = end.1.undone.latest(id);
    assert(run.0[run.1.len() as int] == end);
    assert(winners::greatest(&end.0, id, best));
    assert forall|w: Write| #[trigger] accepted(xs, run.1, id, w) == winners::issued(&end.0, id, w) by {
        assert(!winners::issued(&start.0, id, w));
    }
    if let Some(w) = best {
        assert forall|v: Write| #[trigger] accepted(xs, run.1, id, v) implies !later(v.0, w.0) by {
            assert(winners::issued(&end.0, id, v));
        }
        assert(greatest(xs, run.1, id, w));
    }
    if hidden(xs, run.1, id) {
        let w = choose|w: Write| #[trigger] greatest(xs, run.1, id, w) && w.1;
        assert(winners::issued(&end.0, id, w));
        assert(best.is_some());
        assert(accepted(xs, run.1, id, best.unwrap()));
        pair(w.0, best.unwrap().0);
        assert(w.0 == best.unwrap().0);
        winners::source(&end.0, id, w);
        winners::source(&end.0, id, best.unwrap());
    }
}

pub(crate) proof fn at(
    xs: Seq<DocumentOperation>, run: Trace, id: OperationId, body: Seq<char>, n: int,
)
    requires trace(run.0[0], xs, run), written(run.0[0], id, body), 0 <= n <= run.1.len(),
    ensures
        first_cycle::seeded(run.0[n], id, FIRST_TEXT, body),
        run.0[n].1.undone.inactive(id) == hidden(xs.take(n), run.1.take(n), id),
        displayed(run.0[n], FIRST_TEXT, id, if hidden(xs.take(n), run.1.take(n), id) { seq![] } else { body }),
{
    let start = run.0[0];
    let end = run.0[n];
    crate::document_convergence::prefix(start, xs, run, n);
    assert(first_cycle::seeded(start, id, FIRST_TEXT, body));
    assert(first_cycle::seeded(end, id, FIRST_TEXT, body));
    assert(valid(end));
    assert(crate::targets::changes(&end.0, id, FIRST_TEXT));
    first_cycle::display(end, id, FIRST_TEXT, body);
    document_trace::prefix(start, xs, run, n);
    decision(start, xs.take(n), (run.0.take(n+1), run.1.take(n)), id);
}

#[verifier::opaque]
spec fn outputs(xs: Seq<DocumentOperation>, run: Trace, id: OperationId, body: Seq<char>) -> bool {
    forall|n: int| 0 <= n <= xs.len() ==>
        displayed(#[trigger] run.0[n], FIRST_TEXT, id,
            if hidden(xs.take(n), run.1.take(n), id) { seq![] } else { body })
}

proof fn all(xs: Seq<DocumentOperation>, run: Trace, id: OperationId, body: Seq<char>)
    requires trace(run.0[0], xs, run), written(run.0[0], id, body), run.1.len() == xs.len(),
    ensures outputs(xs, run, id, body),
        displayed(run.0.last(), FIRST_TEXT, id, if hidden(xs, run.1, id) { seq![] } else { body }),
{
    hide(written);
    hide(displayed);
    hide(hidden);
    hide(valid);
    hide(first_cycle::seeded);
    hide(document_trace::step);
    let n = xs.len() as int;
    at(xs, run, id, body, n);
    assert(run.0[n] == run.0.last());
    assert(xs.take(n) =~= xs);
    assert(run.1.take(n) =~= run.1);
    reveal(outputs);
    assert forall|i: int| 0 <= i <= n implies
        displayed(#[trigger] run.0[i], FIRST_TEXT, id,
            if hidden(xs.take(i), run.1.take(i), id) { seq![] } else { body }) by {
        at(xs, run, id, body, i);
    }
}

// The same structural index remains usable after every accepted,
// duplicate or rejected reversal. Its only stamp is the initial patch.
pub(crate) open spec fn view<'a>(s: &'a State, index: &'a BTreeSet<Stamp>) -> History<'a> {
    History { log: &s.0, effects: &s.1, index }
}

#[verifier::opaque]
pub(crate) open spec fn projected(
    s: State, index: &BTreeSet<Stamp>, id: OperationId, text: Seq<char>, show: bool,
) -> bool {
    let h = view(&s, index);
    h.valid() && h.covered() && first_projection::first(&h, id, text, show)
}

#[verifier::spinoff_prover]
pub(crate) proof fn project(
    xs: Seq<DocumentOperation>, run: Trace, index: &BTreeSet<Stamp>, id: OperationId,
    text: Seq<char>, n: int,
)
    requires
        trace(run.0[0], xs, run), written(run.0[0], id, text),
        initial(run.0[0].0.entries()[0], text), 0 <= n <= run.1.len(),
        btree_set_wf(index), index@ == set![(id.sequence, id)],
    ensures projected(run.0[n], index, id, text, !hidden(xs.take(n), run.1.take(n), id)),
{
    at(xs, run, id, text, n);
    first_index::prefix(run.0[0], xs, run, id, text, n);
    let s = run.0[n];
    let h = view(&s, index);
    let show = !hidden(xs.take(n), run.1.take(n), id);
    assert(valid(s));
    assert(h.linked());
    h.inputs();
    assert(first_projection::first(&h, id, text, show));
    reveal(projected);
}

#[verifier::opaque]
spec fn views(
    xs: Seq<DocumentOperation>, run: Trace, index: &BTreeSet<Stamp>, id: OperationId, text: Seq<char>,
) -> bool {
    forall|n: int| 0 <= n <= xs.len() ==>
        projected(#[trigger] run.0[n], index, id, text, !hidden(xs.take(n), run.1.take(n), id))
}

proof fn prefixes(
    xs: Seq<DocumentOperation>, run: Trace, index: &BTreeSet<Stamp>, id: OperationId, text: Seq<char>,
)
    requires trace(run.0[0], xs, run), written(run.0[0], id, text),
        initial(run.0[0].0.entries()[0], text), run.1.len() == xs.len(),
        btree_set_wf(index), index@ == set![(id.sequence, id)],
    ensures views(xs, run, index, id, text),
        projected(run.0.last(), index, id, text, !hidden(xs, run.1, id)),
{
    reveal(views);
    assert forall|n: int| 0 <= n <= xs.len() implies
        projected(#[trigger] run.0[n], index, id, text, !hidden(xs.take(n), run.1.take(n), id)) by {
        project(xs, run, index, id, text, n);
    }
    let n = xs.len() as int;
    assert(run.0[n] == run.0.last());
    assert(xs.take(n) =~= xs);
    assert(run.1.take(n) =~= run.1);
}

pub(crate) fn recorded(state: &State, Ghost(text): Ghost<Seq<char>>)
    -> (out: (OperationId, BTreeSet<Stamp>))
    requires
        valid(*state), state.0.entries().len() == 1, initial(state.0.entries()[0], text),
    ensures
        out.0 == state.0.entries()[0].id, btree_set_wf(&out.1),
        out.1@ == set![(out.0.sequence, out.0)],
{
    let id = state.0.records()[0].id;
    let mut index = BTreeSet::new();
    structural_index::record(&mut index, &state.0.records()[0]);
    proof {
        let op = state.0.entries()[0];
        if let crate::DocumentEdit::Patch(edits) = op.edit {
            assert(structural_index::affects_tree(edits@[0]));
            assert(structural_index::changes_structure(edits@));
        }
        assert(structural_index::structural(op));
        assert(index@ =~= set![(id.sequence, id)]);
    }
    (id, index)
}

#[verifier::spinoff_prover]
fn deliver<
    R: Fn(&Log, OperationId) -> Result<(), ApplyError> + Copy,
    V: Fn(&TextReplica, OperationId, &TextEdit) -> Result<(), ApplyError>,
    M: Fn(&NodeEdit) -> Result<(), ApplyError>,
    A: Fn(&mut TextReplica, &TextOperation) -> Result<ApplyOutcome, ApplyError>,
>(
    writer: [u8; 16], body: String, requests: &[DocumentOperation],
    reference: R, validate_existing: V, relocate: M, apply_existing: A,
) -> (out: (String, Ghost<Trace>, crate::first_steps::Output, Ghost<BTreeSet<Stamp>>))
    requires 0 < body@.len() <= u32::MAX as int + 1,
        forall|i: int| 0 <= i < requests.len() ==> (#[trigger] requests@[i]).edit is SetUndone,
    ensures ({
        let id = issued(writer, 1);
        let run = out.1@;
        &&& written(run.0[0], id, body@)
        &&& trace(run.0[0], requests@, run) && run.1.len() == requests.len()
        &&& out.0@ == if hidden(requests@, run.1, id) { seq![] } else { body@ }
        &&& outputs(requests@, run, id, body@)
        &&& views(requests@, run, &out.3@, id, body@)
        &&& first_refresh::reflects(out.2, body@, !hidden(requests@, run.1, id))
    }),
{
    let bytes = body.as_str().as_bytes().len();
    proof {
        crate::typing::scalar_bound(body@);
        assert(bytes == vstd::utf8::encode_utf8(body@).len());
    }
    let mut state = write(writer, body, reference, validate_existing, relocate, apply_existing);
    let (id, index) = recorded(&state, Ghost(body@));
    let out = document_trace::run(&mut state.0, &mut state.1, requests);
    proof {
        all(requests@, out@, issued(writer, 1), body@);
        assert(state.1.texts@.contains_key(FIRST_TEXT));
    }
    let h = History { log: &state.0, effects: &state.1, index: &index };
    proof {
        prefixes(requests@, out@, &index, id, body@);
        reveal(projected);
        assert(h == view(&state, &index));
    }
    let shown = Ghost(!hidden(requests@, out@.1, id));
    let tree = first_refresh::refresh(&h, id, Ghost(body@), shown);
    (read(&state), out, tree, Ghost(index))
}
}
