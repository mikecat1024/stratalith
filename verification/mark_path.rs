use crate::attachment::forest;
use crate::attachment_values::preserves;
use crate::element::{self, ElementId, ElementSpan, OperationId};
use crate::mark_bounds::aligned;
use crate::mark_effect::{effect, range_update, span};
use crate::registration::covered;
use crate::run_map::Runs;
use crate::scalar_order::full;
use vstd::prelude::*;

verus! {
type Roots = Seq<ElementId>;

// This is the postcondition of isolate, before range_mut visits the interval.
pub(crate) open spec fn isolated(a: Runs, m: Runs, roots: Roots, s: ElementSpan, last: ElementId) -> bool {
    &&& forest(m, roots) && full(a, roots) == full(m, roots)
    &&& aligned(m, s, last) && preserves(a, m)
    &&& forall|id: ElementId| #![trigger covered(a, id)] #![trigger covered(m, id)]
        covered(a, id) == covered(m, id)
}

pub(crate) open spec fn step(a: Runs, b: Runs, roots: Roots, s: ElementSpan, op: OperationId) -> bool {
    exists|m: Runs, last: ElementId| #[trigger] isolated(a, m, roots, s, last)
        && range_update(m, b, s.first, last, op)
}

proof fn one(a: Runs, b: Runs, roots: Roots, s: ElementSpan, op: OperationId)
    requires forest(a, roots), step(a, b, roots, s, op),
    ensures forest(b, roots), full(a, roots) == full(b, roots), effect(a, b, element::ids(s), op),
{
    let (m, last) = choose|m: Runs, last: ElementId| #[trigger] isolated(a, m, roots, s, last)
        && range_update(m, b, s.first, last, op);
    span(a, m, b, roots, s, last, op);
}

pub(crate) open spec fn follows(
    states: Seq<Runs>, a: Runs, roots: Roots, spans: Seq<ElementSpan>, op: OperationId,
) -> bool {
    &&& states.len() == spans.len() + 1 && states[0] == a
    &&& forall|i: int| 0 <= i < spans.len() ==>
        step(states[i], states[i+1], roots, #[trigger] spans[i], op)
}

proof fn prefix(states: Seq<Runs>, a: Runs, roots: Roots, spans: Seq<ElementSpan>, op: OperationId, n: int)
    requires forest(a, roots), follows(states, a, roots, spans, op), 0 <= n <= spans.len(),
    ensures forest(states[n], roots), full(a, roots) == full(states[n], roots),
    decreases n,
{
    if n > 0 {
        prefix(states, a, roots, spans, op, n-1);
        one(states[n-1], states[n], roots, spans[n-1], op);
    }
}

pub(crate) proof fn sequence(states: Seq<Runs>, a: Runs, roots: Roots, spans: Seq<ElementSpan>, op: OperationId)
    requires forest(a, roots), follows(states, a, roots, spans, op),
    ensures forest(states.last(), roots), full(a, roots) == full(states.last(), roots),
        forall|i: int| 0 <= i < spans.len() ==> effect(states[i], states[i+1], element::ids(#[trigger] spans[i]), op),
{
    hide(effect);
    hide(step);
    hide(forest);
    hide(full);
    prefix(states, a, roots, spans, op, spans.len() as int);
    assert forall|i: int| 0 <= i < spans.len() implies
        effect(states[i], states[i+1], element::ids(#[trigger] spans[i]), op) by {
        prefix(states, a, roots, spans, op, i);
        one(states[i], states[i+1], roots, spans[i], op);
    }
}
}
