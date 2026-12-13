use crate::{ApplyError, ApplyOutcome, DocumentOperation, NodeEdit, OperationId, FIRST_TEXT};
use crate::{TextEdit, TextOperation, TextReplica, document_log::Log, replay::issued};
use crate::{document_delivery::{accepted, exact}, document_trace::{self, Reply, State, Trace, trace, valid}};
use crate::{document_winners as winners, first_cycle, first_insert::{read, write, written}, first_replay::displayed};
use crate::{undo_order::{later, pair}, undo_update::Write};
use vstd::prelude::*;

verus! {
// The most recent accepted request for this ID decides visibility.
// Timestamps include the writer tie break and need not follow delivery order.
spec fn greatest(xs: Seq<DocumentOperation>, replies: Seq<Reply>, id: OperationId, w: Write) -> bool {
    &&& accepted(xs, replies, id, w)
    &&& forall|v: Write| #[trigger] accepted(xs, replies, id, v) ==> !later(v.0, w.0)
}

spec fn hidden(xs: Seq<DocumentOperation>, replies: Seq<Reply>, id: OperationId) -> bool {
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

proof fn at(
    xs: Seq<DocumentOperation>, run: Trace, id: OperationId, body: Seq<char>, n: int,
)
    requires trace(run.0[0], xs, run), written(run.0[0], id, body), 0 <= n <= run.1.len(),
    ensures
        first_cycle::seeded(run.0[n], id, FIRST_TEXT, body),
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

fn deliver<
    R: Fn(&Log, OperationId) -> Result<(), ApplyError> + Copy,
    V: Fn(&TextReplica, OperationId, &TextEdit) -> Result<(), ApplyError>,
    M: Fn(&NodeEdit) -> Result<(), ApplyError>,
    A: Fn(&mut TextReplica, &TextOperation) -> Result<ApplyOutcome, ApplyError>,
>(
    writer: [u8; 16], body: String, requests: &[DocumentOperation],
    reference: R, validate_existing: V, relocate: M, apply_existing: A,
) -> (out: (String, Ghost<Trace>))
    requires 0 < body@.len() <= u32::MAX as int + 1,
        forall|i: int| 0 <= i < requests.len() ==> (#[trigger] requests@[i]).edit is SetUndone,
    ensures ({
        let id = issued(writer, 1);
        let run = out.1@;
        &&& written(run.0[0], id, body@)
        &&& trace(run.0[0], requests@, run) && run.1.len() == requests.len()
        &&& out.0@ == if hidden(requests@, run.1, id) { seq![] } else { body@ }
        &&& outputs(requests@, run, id, body@)
    }),
{
    let mut state = write(writer, body, reference, validate_existing, relocate, apply_existing);
    let out = document_trace::run(&mut state.0, &mut state.1, requests);
    proof {
        all(requests@, out@, issued(writer, 1), body@);
        assert(state.1.texts@.contains_key(FIRST_TEXT));
    }
    (read(&state), out)
}
}
