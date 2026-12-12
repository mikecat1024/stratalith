use crate::element::{OperationId, TextOperation};
use crate::historical;
use crate::operation_log::{ApplyOutcome, OperationLog, RecordError};
use crate::undo_history::{Records, consistent, holds, issued};
use crate::undo_update::{Groups, collision, safe, targets, write};
use std::collections::BTreeSet;
use vstd::{prelude::*, std_specs::btree::btree_set_wf, std_specs::cmp::PartialEqSpec};

verus! {
pub(crate) type Log = OperationLog<OperationId, TextOperation>;

// Record indices are also a witness of uniqueness. No monotonicity of
// timestamps, nor any dependency on undo targets, is required.
pub(crate) open spec fn indexed(log: &Log) -> bool {
    &&& log.valid()
    &&& forall|i: int| 0 <= i < log.entries().len() ==> {
        let id = (#[trigger] log.entries()[i]).id;
        &&& log.index().contains_key(id)
        &&& log.index()[id] == i
    }
    &&& forall|id: OperationId| #[trigger] log.index().contains_key(id) ==>
        log.index()[id] < log.entries().len() && log.entries()[log.index()[id] as int].id == id
}

pub(crate) proof fn prefix(log: &Log, xs: Records)
    requires indexed(log), xs.len() <= log.entries().len(), xs == log.entries().take(xs.len() as int),
    ensures consistent(xs),
{
    assert forall|i: int, j: int| 0 <= i < xs.len() && 0 <= j < xs.len() &&
        (#[trigger] xs[i]).edit is SetUndone && (#[trigger] xs[j]).edit is SetUndone &&
        write(xs[i]).0 == write(xs[j]).0 implies write(xs[i]).1 == write(xs[j]).1 by {
        assert(log.entries()[i].id == log.entries()[j].id);
        assert(i == j);
    }
}

pub(crate) proof fn fresh(log: &Log, groups: &Groups, op: TextOperation)
    requires indexed(log), holds(log.entries(), log.entries().len() as int, groups),
        !log.index().contains_key(op.id),
    ensures safe(groups, op),
{
    let xs = log.entries();
    assert forall|id: OperationId| #[trigger] targets(op).contains(id)
        implies !collision(groups.latest(id), write(op)) by {
        if let Some(w) = groups.latest(id) {
            assert(issued(xs, xs.len() as int, id, w));
            let i = choose|i: int| 0 <= i < xs.len() && targets(#[trigger] xs[i]).contains(id) && write(xs[i]) == w;
            assert(log.index().contains_key(xs[i].id));
            assert(w.0.1 != op.id);
        }
    }
}

pub(crate) proof fn committed(before: &Log, after: &Log, op: TextOperation)
    requires indexed(before), after.valid(), !before.index().contains_key(op.id),
        before.entries().len() <= usize::MAX, after.entries().len() > 0,
        after.index() == before.index().insert(op.id, before.entries().len() as usize),
        after.entries() == before.entries().push(after.entries().last()),
        cloned(op, after.entries().last()),
    ensures indexed(after), after.entries().last().eq_spec(&op),
        targets(after.entries().last()) == targets(op), write(after.entries().last()) == write(op),
{
    let xs = before.entries();
    let ys = after.entries();
    assert(ys.last().id == op.id);
    assert forall|i: int| 0 <= i < ys.len() implies {
        let id = (#[trigger] ys[i]).id;
        &&& after.index().contains_key(id)
        &&& after.index()[id] == i
    } by {
        if i < xs.len() {
            assert(before.index().contains_key(xs[i].id));
            assert(xs[i].id != op.id);
        }
    }
    assert forall|id: OperationId| #[trigger] after.index().contains_key(id) implies
        after.index()[id] < ys.len() && ys[after.index()[id] as int].id == id by {
        if id != op.id {
            assert(before.index().contains_key(id));
            assert(before.index()[id] < xs.len());
        }
    }
}

// The callable can inspect the prior log. Its result controls whether the
// ID is consumed. The callback's side effects belong to the caller.
pub(crate) fn record<E, F: FnOnce(&Log) -> Result<(), E>>(
    log: &mut Log, op: &TextOperation, apply: F,
) -> (r: Result<ApplyOutcome, RecordError<E>>)
    requires indexed(old(log)), !old(log).index().contains_key(op.id) ==> apply.requires((old(log),)),
    ensures indexed(final(log)),
        r != Ok(ApplyOutcome::Applied) ==> *final(log) == *old(log),
        match r {
            Ok(ApplyOutcome::Applied) => {
                let xs = final(log).entries();
                &&& !old(log).index().contains_key(op.id)
                &&& apply.ensures((old(log),), Ok(()))
                &&& xs == old(log).entries().push(xs.last())
                &&& xs.last().eq_spec(op) && write(xs.last()) == write(*op)
                &&& targets(xs.last()) == targets(*op)
            },
            Ok(ApplyOutcome::Duplicate) => old(log).index().contains_key(op.id)
                && old(log).entries()[old(log).index()[op.id] as int].eq_spec(op),
            Err(RecordError::ConflictingId) => old(log).index().contains_key(op.id)
                && !old(log).entries()[old(log).index()[op.id] as int].eq_spec(op),
            Err(RecordError::Apply(e)) => !old(log).index().contains_key(op.id)
                && apply.ensures((old(log),), Err(e)),
        },
{
    proof { crate::operation_order::order_laws(); }
    let _before = log.records().len();
    let r = log.try_record(op.id, op, apply);
    proof {
        if r == Ok(ApplyOutcome::Applied) { committed(old(log), log, *op); }
    }
    r
}

// Take any cut of the committed log, including the empty one. Revision
// identity and obtaining the slice from a handle are separate concerns.
pub(crate) fn snapshot(log: &Log, n: usize) -> (r: BTreeSet<OperationId>)
    requires indexed(log), n <= log.entries().len(),
    ensures btree_set_wf(&r), historical::selected(log.entries().take(n as int), r@),
{
    let xs = &log.records()[..n];
    proof {
        assert(xs@ =~= log.entries().take(n as int));
        prefix(log, xs@);
    }
    historical::at(xs)
}
}
