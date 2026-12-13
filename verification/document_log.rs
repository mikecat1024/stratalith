use crate::{DocumentEdit, DocumentOperation, OperationId, OperationLog, targets};
use vstd::{prelude::*, std_specs::cmp::PartialEqSpec};

verus! {
pub(crate) type Log = OperationLog<OperationId, DocumentOperation>;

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

// A repeated delivery must preserve even the order and multiplicity of
// targets. Applying an undo to a set of text nodes has a different contract.
pub(crate) open spec fn same(a: DocumentOperation, b: DocumentOperation) -> bool {
    &&& a.id == b.id
    &&& a.dependencies@ == b.dependencies@
    &&& match (a.edit, b.edit) {
        (DocumentEdit::SetUndone { targets: x, undone: u },
         DocumentEdit::SetUndone { targets: y, undone: v }) => x@ == y@ && u == v,
        _ => false,
    }
}

proof fn equal_ids(x: Vec<OperationId>, y: Vec<OperationId>)
    ensures x.eq_spec(&y) == (x@ == y@),
{
    if x.eq_spec(&y) {
        assert forall|i: int| 0 <= i < x.len() implies x@[i] == y@[i] by {
            crate::operation_order::pair(x@[i], y@[i]);
        }
        assert(x@ =~= y@);
    }
    if x@ == y@ { assert(x.eq_spec(&y)); }
}

pub(crate) proof fn equality(a: DocumentOperation, b: DocumentOperation)
    requires b.edit is SetUndone,
    ensures DocumentOperation::obeys_eq_spec(), a.eq_spec(&b) == same(a, b),
{
    crate::document_operation::undo_fields(a, b);
    equal_ids(a.dependencies, b.dependencies);
    if let (DocumentEdit::SetUndone { targets: x, .. }, DocumentEdit::SetUndone { targets: y, .. })
        = (a.edit, b.edit) {
        equal_ids(x, y);
    }
}

pub(crate) proof fn committed(old: &Log, next: &Log, op: DocumentOperation)
    requires
        indexed(old), op.edit is SetUndone, old.appended(next, op.id, &op),
        next.valid(), old.entries().len() <= usize::MAX,
    ensures
        indexed(next), same(next.entries().last(), op),
        forall|t: OperationId| #[trigger] old.index().contains_key(t) ==> {
            &&& next.index().contains_key(t)
            &&& next.index()[t] == old.index()[t]
            &&& next.entries()[next.index()[t] as int] == old.entries()[old.index()[t] as int]
        },
        forall|t: OperationId, node: OperationId| #[trigger] targets::changes(next, t, node)
            == targets::changes(old, t, node),
{
    let xs = old.entries();
    let ys = next.entries();
    assert(ys.last().id == op.id);
    assert(same(ys.last(), op));
    assert forall|i: int| 0 <= i < ys.len() implies {
        let id = (#[trigger] ys[i]).id;
        &&& next.index().contains_key(id)
        &&& next.index()[id] == i
    } by {
        if i < xs.len() {
            assert(old.index().contains_key(xs[i].id));
            assert(xs[i].id != op.id);
        }
    }
    assert forall|t: OperationId| #[trigger] old.index().contains_key(t) implies {
        &&& next.index().contains_key(t)
        &&& next.index()[t] == old.index()[t]
        &&& ys[next.index()[t] as int] == xs[old.index()[t] as int]
    } by {
        assert(old.index()[t] < xs.len());
    }
    assert forall|t: OperationId| #[trigger] next.index().contains_key(t) implies
        next.index()[t] < ys.len() && ys[next.index()[t] as int].id == t by {
        if t != op.id { assert(old.index().contains_key(t)); }
    }
    assert forall|t: OperationId, node: OperationId| #[trigger] targets::changes(next, t, node)
        == targets::changes(old, t, node) by {
        if t == op.id { assert(ys[next.index()[t] as int].edit is SetUndone); }
    }
}
}
