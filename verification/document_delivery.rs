use crate::{ApplyOutcome, DocumentOperation, OperationId};
use crate::document_trace::{Reply, State, Trace, step, trace};
use crate::document_winners::{issued, records};
use crate::undo_update::Write;
use vstd::prelude::*;

verus! {
// Only a successful first delivery contributes a write. A rejected delivery
// can contribute later if the required patch arrives and the caller retries.
pub(crate) open spec fn accepted(
    requests: Seq<DocumentOperation>, replies: Seq<Reply>, target: OperationId, w: Write,
) -> bool {
    exists|i: int| 0 <= i < replies.len() && (#[trigger] replies[i]) == Ok(ApplyOutcome::Applied)
        && records(requests[i], target, w)
}

proof fn logged(a: State, b: State, op: DocumentOperation, r: Reply, t: OperationId, w: Write)
    requires step(a, b, op, r),
    ensures issued(&b.0, t, w) == (issued(&a.0, t, w)
        || (r == Ok(ApplyOutcome::Applied) && records(op, t, w))),
{
    if r == Ok(ApplyOutcome::Applied) {
        let xs = a.0.entries();
        let ys = b.0.entries();
        assert(ys[xs.len() as int] == ys.last());
        assert(records(ys.last(), t, w) == records(op, t, w));
        if issued(&b.0, t, w) {
            let j = choose|j: int| 0 <= j < ys.len() && records(#[trigger] ys[j], t, w);
            if j < xs.len() {
                assert(xs[j] == ys[j]);
                assert(issued(&a.0, t, w));
            }
        }
        if issued(&a.0, t, w) {
            let j = choose|j: int| 0 <= j < xs.len() && records(#[trigger] xs[j], t, w);
            assert(ys[j] == xs[j]);
            assert(issued(&b.0, t, w));
        }
    }
}

proof fn included(xs: Seq<DocumentOperation>, rs: Seq<Reply>, n: int, t: OperationId, w: Write)
    requires 0 <= n < rs.len() <= xs.len(),
    ensures accepted(xs, rs.take(n+1), t, w) == (accepted(xs, rs.take(n), t, w)
        || (rs[n] == Ok(ApplyOutcome::Applied) && records(xs[n], t, w))),
{
    let before = rs.take(n);
    let after = rs.take(n+1);
    assert(after[n] == rs[n]);
    if accepted(xs, after, t, w) {
        let i = choose|i: int| 0 <= i < after.len() && (#[trigger] after[i]) == Ok(ApplyOutcome::Applied)
            && records(xs[i], t, w);
        if i < n { assert(before[i] == after[i]); }
    }
    if accepted(xs, before, t, w) {
        let i = choose|i: int| 0 <= i < before.len() && (#[trigger] before[i]) == Ok(ApplyOutcome::Applied)
            && records(xs[i], t, w);
        assert(after[i] == before[i]);
    }
}

pub(crate) proof fn prefix(start: State, requests: Seq<DocumentOperation>, run: Trace, n: int)
    requires trace(start, requests, run), 0 <= n <= run.1.len(),
    ensures forall|t: OperationId, w: Write| #[trigger] issued(&run.0[n].0, t, w)
        == (issued(&start.0, t, w) || accepted(requests, run.1.take(n), t, w)),
    decreases n,
{
    if n > 0 {
        let i = n - 1;
        prefix(start, requests, run, i);
        assert(step(run.0[i], run.0[n], requests[i], run.1[i]));
        assert forall|t: OperationId, w: Write| #[trigger] issued(&run.0[n].0, t, w)
            == (issued(&start.0, t, w) || accepted(requests, run.1.take(n), t, w)) by {
            logged(run.0[i], run.0[n], requests[i], run.1[i], t, w);
            included(requests, run.1, i, t, w);
        }
    }
}

pub(crate) proof fn exact(start: State, requests: Seq<DocumentOperation>, run: Trace)
    requires trace(start, requests, run),
    ensures forall|t: OperationId, w: Write| #[trigger] issued(&run.0.last().0, t, w)
        == (issued(&start.0, t, w) || accepted(requests, run.1, t, w)),
{
    let n = run.1.len() as int;
    prefix(start, requests, run, n);
    assert(run.0.last() == run.0[n]);
    assert(run.1.take(n) =~= run.1);
}
}
