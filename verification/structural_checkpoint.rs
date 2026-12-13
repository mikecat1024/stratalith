use super::{Requests, State, Trace, inputs, reserve, run, step, trace, transported, valid};
use crate::{
    BlockSpan, Document, Edit, TextBlockPosition, field::capacity_error, restore_model::storable,
    restore_selection::{preserved, roundtrip}, structural_batch::remaining,
    structural_header::{encodable, endpoints, margin, padded, widths},
    structural_storage::{after, fields, room, slots}, structural_width::{budget, fits, narrow},
    wrap::EditHandler, wrapping::in_bounds,
};
use vstd::prelude::*;

verus! {
type Saved = Result<State, &'static str>;

spec fn additions(xs: Requests, i: int) -> nat
    decreases xs.len() - i,
{
    if 0 <= i < xs.len() { slots(xs[i]@, 0) + additions(xs, i+1) } else { 0 }
}

// All bounds refer only to the starting tree and the proposed edits.
// The edit theorem itself does not require the snapshot format to fit.
spec fn writable(doc: Document, xs: Requests) -> bool {
    &&& room(doc, additions(xs, 0))
    &&& widths(doc, reserve(xs, 0))
    &&& forall|i: int| 0 <= i < xs.len() ==> fields(#[trigger] xs[i]@)
}

proof fn prepare(start: State, xs: Requests, t: Trace, n: int)
    requires trace(start, xs, t), writable(start.0, xs), 0 <= n < t.0.len(),
    ensures ({
        let s = t.0[n];
        &&& room(s.0, additions(xs, n))
        &&& fits(s.0, margin() + reserve(xs, n))
        &&& encodable(s.0, s.1)
    }),
    decreases n,
{
    let (states, replies) = t;
    let b = states[n];
    if n == 0 {
        padded(start.0, reserve(xs, 0));
    } else {
        let i = n - 1;
        prepare(start, xs, t, i);
        let a = states[i];
        let edits = xs[i]@;
        let rest = margin() + reserve(xs, n);
        assert(step(a, b, edits, replies[i]));
        assert(reserve(xs, i) == budget(edits, 0) + reserve(xs, n));
        assert(additions(xs, i) == slots(edits, 0) + additions(xs, n));
        if let Some(cs) = replies[i] {
            assert(fields(edits));
            if crate::trace::single_replace(edits) {
                let copy = super::direct(a.0, b.0, edits, cs, rest);
                assert(edits =~= seq![edits[0]]);
                crate::structural_storage::single(a.0, copy, b.0, edits[0], cs, additions(xs, n));
            } else {
                after(a.0, b.0, edits, cs, additions(xs, n));
                remaining(a.0, b.0, edits, cs, rest);
            }
        } else {
            assert(a == b);
            narrow(a.0, margin() + reserve(xs, i), rest);
        }
    }
    assert(valid(states[n]));
    endpoints(b.0, b.1, reserve(xs, n));
}

proof fn prefix_cost(xs: Requests, n: int, i: int)
    requires 0 <= i <= n <= xs.len(),
    ensures reserve(xs.take(n), i) <= reserve(xs, i),
        additions(xs.take(n), i) <= additions(xs, i),
    decreases n - i,
{
    if i < n {
        assert(xs.take(n)[i] == xs[i]);
        prefix_cost(xs, n, i+1);
    }
}

proof fn shorter(doc: Document, xs: Requests, n: int)
    requires inputs(xs), writable(doc, xs), 0 <= n <= xs.len(),
    ensures inputs(xs.take(n)), writable(doc, xs.take(n)), fits(doc, reserve(xs.take(n), 0)),
{
    let ys = xs.take(n);
    prefix_cost(xs, n, 0);
    assert forall|i: int, j: int| 0 <= i < ys.len() && 0 <= j < ys[i].len()
        implies crate::mutation::member(#[trigger] ys[i]@[j]) by {
        assert(ys[i] == xs[i]);
        assert(crate::mutation::member(xs[i]@[j]));
    }
    assert forall|i: int| 0 <= i < ys.len() implies fields(#[trigger] ys[i]@) by {
        assert(fields(xs[i]@));
    }
    assert(widths(doc, reserve(ys, 0)));
    padded(doc, reserve(ys, 0));
    narrow(doc, margin() + reserve(ys, 0), reserve(ys, 0));
}

// Pick the revision independently of the requests and their outcomes.
// Run the production transaction path up to it and save exactly that state.
fn checkpoint<H: EditHandler>(
    doc: &mut Document, span: &mut BlockSpan, mut requests: Vec<Vec<Edit>>, count: usize,
) -> (r: (Ghost<Trace>, Saved))
    requires
        valid((*old(doc), *old(span))), inputs(requests@), writable(*old(doc), requests@),
        count <= requests.len(),
    ensures ({
        let t = r.0@;
        let saved = r.1;
        &&& trace((*old(doc), *old(span)), requests@.take(count as int), t)
        &&& t.1.len() == count && t.0.last() == (*final(doc), *final(span))
        &&& forall|i: int, j: int, p: TextBlockPosition| 0 <= i <= j <= count && in_bounds(t.0[i].0, p)
            ==> #[trigger] transported(t, i, j, p)
        &&& storable(*final(doc)) && encodable(*final(doc), *final(span))
        &&& match saved {
            Ok((restored, range)) => preserved(*final(doc), *final(span), restored, range),
            Err(e) => capacity_error(e),
        }
    }),
{
    let ghost all = requests@;
    while requests.len() > count
        invariant count <= requests.len() <= all.len(), requests@ == all.take(requests.len() as int),
        decreases requests.len(),
    {
        requests.pop();
        assert(requests@ =~= all.take(requests.len() as int));
    }
    proof { shorter(*doc, all, count as int); }
    let t = run::<H>(doc, span, requests);
    proof { prepare((*old(doc), *old(span)), all.take(count as int), t@, count as int); }
    let saved = roundtrip(doc, *span);
    (t, saved)
}
}
