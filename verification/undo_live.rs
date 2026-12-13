use crate::admission::ApplyError;
use crate::attachment::forest;
use crate::element::{OperationId, TextOperation};
use crate::operation_log::ApplyOutcome;
use crate::replica_capacity::within_limit;
use crate::state::TextState;
use crate::tail_index::cached;
use crate::undo_history::{self, Records, greatest, holds, issued};
use crate::undo_log::{self, Log, indexed};
use crate::undo_update::{Groups, Write, processed, targets, write};
use vstd::{prelude::*, std_specs::btree::btree_map_wf, std_specs::cmp::PartialEqSpec};

verus! {
pub(crate) open spec fn ready(log: &Log, state: &TextState) -> bool {
    let u = &state.union;
    &&& indexed(log)
    &&& holds(log.entries(), log.entries().len() as int, &state.undone_groups)
    &&& state.undone_groups.well_formed()
    &&& btree_map_wf(&u.runs)
    &&& forest(u.runs@, u.roots@)
    &&& within_limit(u.runs@)
    &&& cached(u.runs@, u.roots@, &state.undone_groups, u.order@)
}

pub(crate) open spec fn refreshed(a: &TextState, b: &TextState, op: TextOperation) -> bool {
    &&& b.union.runs == a.union.runs && b.union.roots == a.union.roots
    &&& b.undone_groups.well_formed()
    &&& processed(&a.undone_groups, &b.undone_groups, targets(op), write(op))
    &&& cached(b.union.runs@, b.union.roots@, &b.undone_groups, b.union.order@)
}

pub(crate) open spec fn result(
    log: &Log, next: &Log, a: &TextState, b: &TextState,
    op: TextOperation, r: Result<ApplyOutcome, ApplyError>,
) -> bool {
    if log.index().contains_key(op.id) {
        &&& *a == *b && *log == *next
        &&& r == if log.entries()[log.index()[op.id] as int].eq_spec(&op) {
            Ok(ApplyOutcome::Duplicate)
        } else { Err(ApplyError::ConflictingOperation(op.id)) }
    } else {
        &&& r == Ok(ApplyOutcome::Applied)
        &&& refreshed(a, b, op)
        &&& next.entries() == log.entries().push(next.entries().last())
        &&& next.entries().last().eq_spec(&op)
        &&& targets(next.entries().last()) == targets(op) && write(next.entries().last()) == write(op)
        &&& next.index() == log.index().insert(op.id, log.entries().len() as usize)
    }
}

// Appending a record cannot change the winning write in an older prefix.
proof fn lift(xs: Records, ys: Records, g: &Groups)
    requires holds(xs, xs.len() as int, g), ys.len() > 0, ys == xs.push(ys.last()),
    ensures holds(ys, xs.len() as int, g),
{
    let n = xs.len() as int;
    assert forall|id: OperationId, w: Write| #[trigger] issued(xs, n, id, w)
        == #[trigger] issued(ys, n, id, w) by {
        if issued(xs, n, id, w) {
            let i = choose|i: int| 0 <= i < n && targets(#[trigger] xs[i]).contains(id) && write(xs[i]) == w;
            assert(xs[i] == ys[i]);
        }
        if issued(ys, n, id, w) {
            let i = choose|i: int| 0 <= i < n && targets(#[trigger] ys[i]).contains(id) && write(ys[i]) == w;
            assert(xs[i] == ys[i]);
        }
    }
    assert forall|id: OperationId| greatest(ys, n, id, #[trigger] g.latest(id)) by {
        let best = g.latest(id);
        assert(greatest(xs, n, id, best));
        if best.is_some() {
            assert(issued(xs, n, id, best.unwrap()));
            assert(issued(ys, n, id, best.unwrap()));
        }
        assert forall|w: Write| #[trigger] issued(ys, n, id, w) implies
            best.is_some() && !crate::undo_order::later(w.0, best.unwrap().0) by {
            assert(issued(xs, n, id, w));
        }
    }
}

pub(crate) proof fn committed(
    log: &Log, next: &Log, a: &TextState, b: &TextState, op: TextOperation,
)
    requires ready(log, a), refreshed(a, b, op), !log.index().contains_key(op.id), next.valid(),
        log.entries().len() <= usize::MAX, next.entries().len() > 0,
        next.index() == log.index().insert(op.id, log.entries().len() as usize),
        next.entries() == log.entries().push(next.entries().last()),
        cloned(op, next.entries().last()),
    ensures ready(next, b), next.entries().last().eq_spec(&op),
        targets(next.entries().last()) == targets(op), write(next.entries().last()) == write(op),
{
    undo_log::committed(log, next, op);
    let n = log.entries().len() as int;
    lift(log.entries(), next.entries(), &a.undone_groups);
    assert(next.entries()[n] == next.entries().last());
    undo_history::advance(next.entries(), n, &a.undone_groups, &b.undone_groups);
}
}
