use crate::{ApplyOutcome, DocumentOperation, OperationId};
use crate::document_causal::{applied, ordered, repeated};
use crate::document_convergence::converge;
use crate::document_delivery::{accepted, exact};
use crate::document_log::same;
use crate::document_render::{origins, same_text};
use crate::document_trace::{State, Trace, agree, trace, valid};
use crate::document_winners::{issued, records, same_writes};
use crate::undo_update::Write;
use vstd::prelude::*;

verus! {
// Equality of the delivered updates ignores delivery order and multiplicity,
// but keeps IDs, dependencies and target lists, including their order.
pub(crate) open spec fn included(xs: Seq<DocumentOperation>, ys: Seq<DocumentOperation>) -> bool {
    forall|i: int| #![trigger xs[i]] 0 <= i < xs.len() ==> exists|j: int| 0 <= j < ys.len()
        && same(xs[i], #[trigger] ys[j])
}

spec fn sent(xs: Seq<DocumentOperation>, t: OperationId, w: Write) -> bool {
    exists|i: int| 0 <= i < xs.len() && records(#[trigger] xs[i], t, w)
}

proof fn contains(xs: Seq<DocumentOperation>, ys: Seq<DocumentOperation>, t: OperationId, w: Write)
    requires included(xs, ys), sent(xs, t, w),
    ensures sent(ys, t, w),
{
    let i = choose|i: int| 0 <= i < xs.len() && records(#[trigger] xs[i], t, w);
    let j = choose|j: int| 0 <= j < ys.len() && same(xs[i], #[trigger] ys[j]);
    assert(records(ys[j], t, w));
}

proof fn first(
    start: State, xs: Seq<DocumentOperation>, i: int, t: OperationId, w: Write,
) -> (j: int)
    requires ordered(start, xs), 0 <= i < xs.len(), records(xs[i], t, w),
    ensures 0 <= j <= i, records(xs[j], t, w), !repeated(xs, j),
    decreases i,
{
    if repeated(xs, i) {
        let k = choose|k: int| 0 <= k < i && (#[trigger] xs[k]).id == xs[i].id;
        assert(same(xs[k], xs[i]));
        first(start, xs, k, t, w)
    } else {
        i
    }
}

proof fn received(start: State, xs: Seq<DocumentOperation>, run: Trace)
    requires valid(start), ordered(start, xs), trace(start, xs, run), run.1.len() == xs.len(),
    ensures forall|t: OperationId, w: Write| #[trigger] issued(&run.0.last().0, t, w)
        == (issued(&start.0, t, w) || sent(xs, t, w)),
{
    applied(start, xs, run);
    exact(start, xs, run);
    assert forall|t: OperationId, w: Write| #[trigger] issued(&run.0.last().0, t, w)
        == (issued(&start.0, t, w) || sent(xs, t, w)) by {
        if sent(xs, t, w) {
            let i = choose|i: int| 0 <= i < xs.len() && records(#[trigger] xs[i], t, w);
            let j = first(start, xs, i, t, w);
            assert(run.1[j] == Ok(ApplyOutcome::Applied));
            assert(accepted(xs, run.1, t, w));
        }
        if accepted(xs, run.1, t, w) {
            let i = choose|i: int| 0 <= i < run.1.len() &&
                (#[trigger] run.1[i]) == Ok(ApplyOutcome::Applied) && records(xs[i], t, w);
            assert(sent(xs, t, w));
        }
    }
}

pub(crate) proof fn agreement(
    start: State, xs: Seq<DocumentOperation>, ys: Seq<DocumentOperation>, left: Trace, right: Trace,
)
    requires
        valid(start), origins(start), ordered(start, xs), ordered(start, ys),
        included(xs, ys), included(ys, xs), trace(start, xs, left), trace(start, ys, right),
        left.1.len() == xs.len(), right.1.len() == ys.len(),
    ensures agree(left.0.last(), right.0.last()), same_text(left.0.last(), right.0.last()),
{
    hide(issued);
    hide(ordered);
    hide(included);
    hide(sent);
    hide(same_text);
    hide(agree);
    hide(trace);
    hide(valid);
    hide(origins);
    received(start, xs, left);
    received(start, ys, right);
    assert forall|t: OperationId, w: Write|
        #![trigger issued(&left.0.last().0, t, w)] #![trigger issued(&right.0.last().0, t, w)]
        issued(&left.0.last().0, t, w) == issued(&right.0.last().0, t, w) by {
        if sent(xs, t, w) { contains(xs, ys, t, w); }
        if sent(ys, t, w) { contains(ys, xs, t, w); }
    }
    assert(same_writes(&left.0.last().0, &right.0.last().0));
    converge(start, xs, ys, left, right);
}
}
