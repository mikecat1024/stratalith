use crate::admission::ApplyError;
use crate::element::OperationId;
use crate::operation_log::ApplyOutcome;
use crate::state::TextState;
use crate::undo_agreement::same_updates;
use crate::undo_history::{Records, issued};
use crate::undo_log::{Log, indexed};
use crate::undo_update::{Write, targets, write};
use vstd::{prelude::*, std_specs::cmp::PartialEqSpec};

verus! {
pub(crate) open spec fn seen(xs: Records, id: OperationId) -> bool {
    exists|i: int| 0 <= i < xs.len() && (#[trigger] xs[i]).id == id
}

pub(crate) open spec fn forecast(base: &Log, ops: Records, n: int) -> Records
    decreases n,
{
    if n <= 0 { base.entries() } else {
        let prior = forecast(base, ops, n - 1);
        let op = ops[n - 1];
        if seen(prior, op.id) { prior } else { prior.push(op) }
    }
}

pub(crate) open spec fn matches_log(log: &Log, xs: Records) -> bool {
    &&& log.entries().len() == xs.len()
    &&& forall|i: int| #![trigger xs[i]] #![trigger log.entries()[i]] 0 <= i < xs.len() ==> {
        &&& log.entries()[i].id == xs[i].id
        &&& (log.entries()[i].edit is SetUndone) == (xs[i].edit is SetUndone)
        &&& targets(log.entries()[i]) == targets(xs[i])
        &&& write(log.entries()[i]) == write(xs[i])
    }
}

pub(crate) proof fn start(base: &Log, ops: Records)
    requires indexed(base),
    ensures matches_log(base, forecast(base, ops, 0)),
{
}

pub(crate) proof fn step(
    base: &Log, ops: Records, n: int, log: &Log, next: &Log, a: &TextState, b: &TextState,
    r: Result<ApplyOutcome, ApplyError>,
)
    requires
        0 <= n < ops.len(), indexed(log), indexed(next), matches_log(log, forecast(base, ops, n)),
        crate::undo_live::result(log, next, a, b, ops[n], r),
    ensures matches_log(next, forecast(base, ops, n + 1)),
{
    let xs = forecast(base, ops, n);
    let op = ops[n];
    if log.index().contains_key(op.id) {
        let i = log.index()[op.id] as int;
        assert(xs[i].id == op.id);
        assert(seen(xs, op.id));
    } else {
        if seen(xs, op.id) {
            let i = choose|i: int| 0 <= i < xs.len() && (#[trigger] xs[i]).id == op.id;
            assert(log.index().contains_key(log.entries()[i].id));
            assert(false);
        }
        let last = next.entries().last();
        assert(last.eq_spec(&op));
        assert(targets(last) == targets(op));
        assert(write(last) == write(op));
        let ys = xs.push(op);
        assert forall|i: int| 0 <= i < ys.len() implies {
            &&& (#[trigger] next.entries()[i]).id == ys[i].id
            &&& (next.entries()[i].edit is SetUndone) == (ys[i].edit is SetUndone)
            &&& targets(next.entries()[i]) == targets(ys[i])
            &&& write(next.entries()[i]) == write(ys[i])
        } by {
            if i < xs.len() { assert(next.entries()[i] == log.entries()[i]); }
        }
    }
}

pub(crate) proof fn same(log: &Log, xs: Records)
    requires matches_log(log, xs),
    ensures same_updates(log.entries(), xs),
{
    let ys = log.entries();
    assert forall|id: OperationId, w: Write| #[trigger] issued(ys, ys.len() as int, id, w)
        == #[trigger] issued(xs, xs.len() as int, id, w) by {
        if issued(ys, ys.len() as int, id, w) {
            let i = choose|i: int| 0 <= i < ys.len() && targets(#[trigger] ys[i]).contains(id) && write(ys[i]) == w;
            assert(targets(xs[i]).contains(id));
        }
        if issued(xs, xs.len() as int, id, w) {
            let i = choose|i: int| 0 <= i < xs.len() && targets(#[trigger] xs[i]).contains(id) && write(xs[i]) == w;
            assert(targets(ys[i]).contains(id));
        }
    }
}
}
