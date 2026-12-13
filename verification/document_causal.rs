use crate::{ApplyOutcome, DocumentEdit, DocumentOperation, OperationId, dependencies, targets};
use crate::document_effects::accepted;
use crate::document_log::{Log, indexed, same};
use crate::document_trace::{State, Trace, step, trace};
use vstd::prelude::*;

verus! {
type Requests = Seq<DocumentOperation>;

pub(crate) open spec fn repeated(xs: Requests, i: int) -> bool {
    exists|j: int| 0 <= j < i && (#[trigger] xs[j]).id == xs[i].id
}

pub(crate) open spec fn earlier(xs: Requests, n: int, id: OperationId) -> bool {
    exists|j: int| 0 <= j < n && (#[trigger] xs[j]).id == id
}

// Targets are patches in the common starting log. Dependencies can also
// name earlier deliveries. Concurrent requests need no relative order.
pub(crate) open spec fn ordered(start: State, xs: Requests) -> bool {
    forall|i: int| 0 <= i < xs.len() ==> {
        let op = #[trigger] xs[i];
        &&& op.id.operation == 0 && op.id.sequence > 0
        &&& !start.0.index().contains_key(op.id)
        &&& op.edit matches DocumentEdit::SetUndone { targets, .. }
            && targets::valid(&start.0, op.id, targets@)
        &&& forall|j: int| 0 <= j < xs.len() && (#[trigger] xs[j]).id == op.id ==> same(op, xs[j])
        &&& forall|j: int| 0 <= j < op.dependencies@.len() ==> {
            let dep = #[trigger] op.dependencies@[j];
            &&& dep.sequence < op.id.sequence
            &&& start.0.index().contains_key(dep) || earlier(xs, i, dep)
        }
    }
}

// Retain the initial records and identify exactly which request IDs have
// been committed. A later copy must match the committed payload as well.
spec fn logged(start: &Log, now: &Log, xs: Requests, n: int) -> bool {
    &&& forall|id: OperationId| #[trigger] start.index().contains_key(id) ==> {
        &&& now.index().contains_key(id)
        &&& now.entries()[now.index()[id] as int] == start.entries()[start.index()[id] as int]
    }
    &&& forall|j: int| 0 <= j < xs.len() ==> {
        let op = #[trigger] xs[j];
        &&& now.index().contains_key(op.id) == earlier(xs, n, op.id)
        &&& now.index().contains_key(op.id) ==> same(now.entries()[now.index()[op.id] as int], op)
    }
}

proof fn present(xs: Requests, n: int, id: OperationId)
    requires 0 <= n < xs.len(),
    ensures earlier(xs, n+1, id) == (earlier(xs, n, id) || xs[n].id == id),
{
    if earlier(xs, n+1, id) {
        let j = choose|j: int| 0 <= j < n+1 && (#[trigger] xs[j]).id == id;
        if j < n { assert(earlier(xs, n, id)); }
    }
    if earlier(xs, n, id) {
        let j = choose|j: int| 0 <= j < n && (#[trigger] xs[j]).id == id;
        assert(earlier(xs, n+1, xs[j].id));
    }
}

proof fn allowed(start: State, now: &Log, xs: Requests, i: int)
    requires ordered(start, xs), logged(&start.0, now, xs, i), 0 <= i < xs.len(),
    ensures accepted(now, xs[i]),
{
    let op = xs[i];
    assert forall|j: int| 0 <= j < op.dependencies@.len() implies {
        let dep = #[trigger] op.dependencies@[j];
        now.index().contains_key(dep) && dep.sequence < op.id.sequence
    } by {
        let dep = op.dependencies@[j];
        if !start.0.index().contains_key(dep) {
            assert(earlier(xs, i, dep));
            let k = choose|k: int| 0 <= k < i && (#[trigger] xs[k]).id == dep;
            assert(now.index().contains_key(xs[k].id));
        }
    }
    assert(dependencies::admissible(now, &op));
    if let DocumentEdit::SetUndone { targets, .. } = op.edit {
        assert forall|j: int| 0 <= j < targets.len() implies
            targets::patch(now, op.id, #[trigger] targets@[j]) by {
            assert(targets::patch(&start.0, op.id, targets@[j]));
        }
    }
}

proof fn advance(start: State, xs: Requests, run: Trace, i: int)
    requires trace(start, xs, run), ordered(start, xs), 0 <= i < run.1.len(),
        logged(&start.0, &run.0[i].0, xs, i),
    ensures logged(&start.0, &run.0[i+1].0, xs, i+1),
        run.1[i] == if repeated(xs, i) { Ok(ApplyOutcome::Duplicate) } else { Ok(ApplyOutcome::Applied) },
{
    let a = &run.0[i].0;
    let b = &run.0[i+1].0;
    let op = xs[i];
    assert(indexed(a));
    assert(step(run.0[i], run.0[i+1], op, run.1[i]));
    allowed(start, a, xs, i);
    assert(a.index().contains_key(op.id) == repeated(xs, i));
    if repeated(xs, i) {
        assert(same(a.entries()[a.index()[op.id] as int], op));
        assert(*a == *b);
    } else {
        assert(b.entries()[a.entries().len() as int] == b.entries().last());
    }
    assert forall|id: OperationId| #[trigger] a.index().contains_key(id) implies {
        &&& b.index().contains_key(id)
        &&& b.entries()[b.index()[id] as int] == a.entries()[a.index()[id] as int]
    } by {
        assert(a.index()[id] < a.entries().len());
    }
    assert forall|j: int| 0 <= j < xs.len() implies {
        let x = #[trigger] xs[j];
        &&& b.index().contains_key(x.id) == earlier(xs, i+1, x.id)
        &&& b.index().contains_key(x.id) ==> same(b.entries()[b.index()[x.id] as int], x)
    } by {
        let x = xs[j];
        present(xs, i, x.id);
        if x.id == op.id && !repeated(xs, i) {
            assert(same(op, x));
            assert(b.entries()[b.index()[x.id] as int] == b.entries().last());
        }
    }
}

proof fn prefix(start: State, xs: Requests, run: Trace, n: int)
    requires trace(start, xs, run), ordered(start, xs), 0 <= n <= run.1.len(),
    ensures logged(&start.0, &run.0[n].0, xs, n),
    decreases n,
{
    if n > 0 {
        prefix(start, xs, run, n-1);
        advance(start, xs, run, n-1);
    }
}

pub(crate) proof fn applied(start: State, xs: Requests, run: Trace)
    requires trace(start, xs, run), ordered(start, xs),
    ensures forall|i: int| 0 <= i < run.1.len() ==> #[trigger] run.1[i] ==
        if repeated(xs, i) { Ok(ApplyOutcome::Duplicate) } else { Ok(ApplyOutcome::Applied) },
{
    assert forall|i: int| 0 <= i < run.1.len() implies #[trigger] run.1[i] ==
        (if repeated(xs, i) { Ok(ApplyOutcome::Duplicate) } else { Ok(ApplyOutcome::Applied) }) by {
        prefix(start, xs, run, i);
        advance(start, xs, run, i);
    }
}
}
