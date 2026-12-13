use crate::{DocumentEdit, DocumentOperation, OperationId, UndoState};
use crate::document_log::{Log, indexed, same};
use crate::undo_order::{later, pair, transitive};
use crate::undo_update::{Write, collision, processed};
use vstd::prelude::*;

verus! {
pub(crate) open spec fn records(op: DocumentOperation, target: OperationId, w: Write) -> bool {
    match op.edit {
        DocumentEdit::SetUndone { targets, undone } =>
            targets@.contains(target) && w == ((op.id.sequence, op.id), undone),
        DocumentEdit::Patch(_) => false,
    }
}

pub(crate) open spec fn issued(log: &Log, target: OperationId, w: Write) -> bool {
    exists|i: int| 0 <= i < log.entries().len() &&
        records(#[trigger] log.entries()[i], target, w)
}

pub(crate) open spec fn greatest(log: &Log, target: OperationId, best: Option<Write>) -> bool {
    &&& best.is_some() ==> issued(log, target, best.unwrap())
    &&& forall|w: Write| #[trigger] issued(log, target, w) ==>
        best.is_some() && !later(w.0, best.unwrap().0)
}

pub(crate) open spec fn holds(log: &Log, groups: &UndoState) -> bool {
    forall|target: OperationId| greatest(log, target, #[trigger] groups.latest(target))
}

pub(crate) proof fn empty(log: &Log, groups: &UndoState)
    requires log.entries().len() == 0,
        forall|target: OperationId| #[trigger] groups.latest(target) == None,
    ensures holds(log, groups),
{
    assert forall|target: OperationId| greatest(log, target, #[trigger] groups.latest(target)) by {
        assert forall|w: Write| !#[trigger] issued(log, target, w) by {}
    }
}

pub(crate) proof fn source(log: &Log, target: OperationId, w: Write)
    requires indexed(log), issued(log, target, w),
    ensures log.index().contains_key(w.0.1),
        records(log.entries()[log.index()[w.0.1] as int], target, w),
{
    let i = choose|i: int| 0 <= i < log.entries().len() &&
        records(#[trigger] log.entries()[i], target, w);
    assert(log.entries()[i].id == w.0.1);
}

pub(crate) proof fn fresh(
    log: &Log, groups: &UndoState, id: OperationId, targets: Seq<OperationId>, undone: bool,
)
    requires indexed(log), holds(log, groups), !log.index().contains_key(id),
    ensures crate::document_membership::safe(groups, id, targets, undone),
{
    assert forall|t: OperationId| #[trigger] targets.contains(t) implies
        !collision(groups.latest(t), ((id.sequence, id), undone)) by {
        if let Some(w) = groups.latest(t) {
            source(log, t, w);
        }
    }
}

proof fn append(
    log: &Log, next: &Log, a: &UndoState, b: &UndoState, ids: Seq<OperationId>, new: Write,
)
    requires holds(log, a), next.entries() == log.entries().push(next.entries().last()),
        forall|t: OperationId, w: Write| #[trigger] records(next.entries().last(), t, w)
            == (ids.contains(t) && w == new),
        processed(a, b, ids, new),
    ensures holds(next, b),
{
    let xs = log.entries();
    let ys = next.entries();
    let n = xs.len() as int;
    assert(ys[n] == ys.last());
    assert forall|t: OperationId| greatest(next, t, #[trigger] b.latest(t)) by {
        let prior = a.latest(t);
        let best = b.latest(t);
        assert(greatest(log, t, prior));
        if let Some(w) = best {
            if best == prior {
                let i = choose|i: int| 0 <= i < xs.len() && records(#[trigger] xs[i], t, w);
                assert(ys[i] == xs[i]);
            } else {
                assert(records(ys[n], t, w));
            }
            assert(issued(next, t, w));
        }
        assert forall|w: Write| #[trigger] issued(next, t, w) implies
            best.is_some() && !later(w.0, best.unwrap().0) by {
            let i = choose|i: int| 0 <= i < ys.len() && records(#[trigger] ys[i], t, w);
            if i < n {
                assert(xs[i] == ys[i]);
                assert(issued(log, t, w));
                if best != prior {
                    pair(new.0, prior.unwrap().0);
                    transitive(w.0, new.0, prior.unwrap().0);
                }
            } else {
                assert(records(ys.last(), t, w));
                pair(new.0, new.0);
            }
        }
    }
}

pub(crate) proof fn committed(
    log: &Log, next: &Log, a: &UndoState, b: &UndoState,
    op: DocumentOperation, ids: Seq<OperationId>, flag: bool,
)
    requires holds(log, a),
        op.edit matches DocumentEdit::SetUndone { targets, undone } && targets@ == ids && undone == flag,
        next.entries() == log.entries().push(next.entries().last()),
        same(next.entries().last(), op),
        processed(a, b, ids, ((op.id.sequence, op.id), flag)),
    ensures holds(next, b),
{
    append(log, next, a, b, ids, ((op.id.sequence, op.id), flag));
}

pub(crate) proof fn patch(log: &Log, next: &Log, groups: &UndoState)
    requires holds(log, groups), next.entries() == log.entries().push(next.entries().last()),
        next.entries().last().edit is Patch,
    ensures holds(next, groups),
{
    let id = next.entries().last().id;
    append(log, next, groups, groups, seq![], ((id.sequence, id), false));
}

pub(crate) open spec fn same_writes(left: &Log, right: &Log) -> bool {
    forall|t: OperationId, w: Write| #![trigger issued(left, t, w)] #![trigger issued(right, t, w)]
        issued(left, t, w) == issued(right, t, w)
}

pub(crate) proof fn converge(left: &Log, right: &Log, a: &UndoState, b: &UndoState)
    requires indexed(left), holds(left, a), holds(right, b), same_writes(left, right),
    ensures forall|t: OperationId| #[trigger] a.latest(t) == b.latest(t),
        forall|t: OperationId| #[trigger] a.inactive(t) == b.inactive(t),
{
    assert forall|t: OperationId| #[trigger] a.latest(t) == b.latest(t) by {
        let x = a.latest(t);
        let y = b.latest(t);
        assert(greatest(left, t, x));
        assert(greatest(right, t, y));
        if x.is_some() || y.is_some() {
            assert(x.is_some() && y.is_some());
            pair(x.unwrap().0, y.unwrap().0);
            assert(x.unwrap().0 == y.unwrap().0);
            source(left, t, x.unwrap());
            source(left, t, y.unwrap());
        }
    }
}
}
