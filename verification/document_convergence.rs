use crate::{ApplyOutcome, DocumentOperation, ElementId, OperationId};
use crate::document_render::{keep, matching, origins, preserved, render, same_text, updated_step};
use crate::document_trace::{Reply, State, Trace, agree, agreement, patches, step, trace, valid};
use crate::document_winners::same_writes;
use crate::targets::changes;
use vstd::prelude::*;

verus! {
pub(crate) open spec fn retains(start: State, now: State) -> bool {
    &&& start.1.texts@.dom() == now.1.texts@.dom()
    &&& forall|node: OperationId| #[trigger] start.1.texts@.contains_key(node)
        ==> preserved(&start.1.texts@[node], &now.1.texts@[node])
}

proof fn advance(start: State, a: State, b: State, op: DocumentOperation, reply: Reply)
    requires retains(start, a), valid(a), step(a, b, op, reply),
    ensures retains(start, b),
{
    if reply == Ok(ApplyOutcome::Applied) {
        assert(updated_step(a, b));
        keep(a, b);
        assert forall|node: OperationId| #[trigger] start.1.texts@.contains_key(node) implies
            preserved(&start.1.texts@[node], &b.1.texts@[node]) by {
            assert(a.1.texts@.contains_key(node));
        }
    }
}

proof fn transfer(start: State, now: State)
    requires origins(start), retains(start, now), patches(&start.0, &now.0),
    ensures origins(now),
{
    assert forall|node: OperationId| #[trigger] now.1.texts@.contains_key(node) implies {
        let m = now.1.texts@[node].state.union.runs@;
        forall|k: ElementId| #[trigger] m.contains_key(k) ==> {
            &&& changes(&now.0, m[k].first.insertion, node)
            &&& forall|id: OperationId| #[trigger] m[k].deletions@.contains(id) ==>
                changes(&now.0, id, node)
        }
    } by {
        assert(start.1.texts@.contains_key(node));
        assert(start.1.texts@[node].state.union.runs == now.1.texts@[node].state.union.runs);
    }
}

// Failed requests and duplicates count as steps. Neither can change the
// insertion forest or the patches to which its deletion marks refer.
pub(crate) proof fn prefix(start: State, requests: Seq<DocumentOperation>, run: Trace, n: int)
    requires trace(start, requests, run), origins(start), 0 <= n <= run.1.len(),
    ensures valid(run.0[n]), patches(&start.0, &run.0[n].0),
        retains(start, run.0[n]), origins(run.0[n]),
    decreases n,
{
    if n > 0 {
        prefix(start, requests, run, n-1);
        advance(start, run.0[n-1], run.0[n], requests[n-1], run.1[n-1]);
    }
    transfer(start, run.0[n]);
}

proof fn compare(start: State, a: State, b: State)
    requires valid(a), valid(b), origins(a), agree(a, b),
        retains(start, a), retains(start, b), patches(&start.0, &a.0), patches(&start.0, &b.0),
    ensures same_text(a, b),
{
    assert forall|node: OperationId| #[trigger] a.1.texts@.contains_key(node) implies
        matching(&a.1.texts@[node], &b.1.texts@[node]) by {
        let x = &a.1.texts@[node];
        let y = &b.1.texts@[node];
        let g = &x.state.undone_groups;
        let h = &y.state.undone_groups;
        assert(start.1.texts@.contains_key(node));
        assert(b.1.texts@.contains_key(node));
        assert(preserved(x, y));
        assert forall|id: OperationId| #[trigger] changes(&a.0, id, node) implies
            g.inactive(id) == h.inactive(id) by {
            assert(changes(&start.0, id, node));
            assert(changes(&b.0, id, node));
            assert(g.latest(id) == h.latest(id));
        }
        render(x, y);
    }
}

// Delivery orders and lengths may differ. The hypothesis concerns accepted
// writes, so a rejected update needs a successful retry to count as delivered.
pub(crate) proof fn converge(
    start: State, xs: Seq<DocumentOperation>, ys: Seq<DocumentOperation>, left: Trace, right: Trace,
)
    requires valid(start), origins(start), trace(start, xs, left), trace(start, ys, right),
        same_writes(&left.0.last().0, &right.0.last().0),
    ensures agree(left.0.last(), right.0.last()), same_text(left.0.last(), right.0.last()),
        retains(start, left.0.last()), retains(start, right.0.last()),
        origins(left.0.last()), origins(right.0.last()),
{
    prefix(start, xs, left, left.1.len() as int);
    prefix(start, ys, right, right.1.len() as int);
    assert(left.0.last() == left.0[left.1.len() as int]);
    assert(right.0.last() == right.0[right.1.len() as int]);
    agreement(start, start, xs, ys, left, right);
    compare(start, left.0.last(), right.0.last());
}
}
