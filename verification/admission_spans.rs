use crate::admission_lookup::{agreement, matching};
use crate::element::{ElementId, ElementSpan, OperationId, expand, ids, valid};
use crate::registration::covered;
use crate::registration_history::Log;
use crate::run_map::Runs;
use vstd::prelude::*;

verus! {
pub(crate) open spec fn last(span: ElementSpan) -> ElementId {
    ElementId { insertion: span.first.insertion, character: span.last }
}

spec fn ends(m: Runs, spans: Seq<ElementSpan>) -> bool {
    forall|i: int| 0 <= i < spans.len() ==>
        covered(m, (#[trigger] spans[i]).first) && covered(m, last(spans[i]))
}

spec fn all(m: Runs, xs: Seq<ElementId>) -> bool {
    forall|j: int| 0 <= j < xs.len() ==> covered(m, #[trigger] xs[j])
}

// A single insertion allocates consecutive scalar IDs even if later edits
// split it into many runs. Other insertions have distinct IDs.
proof fn span(m: Runs, log: Log, index: Map<OperationId, usize>, s: ElementSpan)
    requires agreement(m, log, index), s.first.character <= s.last, covered(m, last(s)),
    ensures all(m, ids(s)),
{
    let xs = ids(s);
    matching(m, log, index, last(s));
    assert forall|j: int| 0 <= j < xs.len() implies covered(m, #[trigger] xs[j]) by {
        assert(s.first.character + j <= s.last);
        assert(xs[j].character <= s.last);
        matching(m, log, index, xs[j]);
    }
}

proof fn concat(m: Runs, left: Seq<ElementId>, right: Seq<ElementId>)
    ensures all(m, left + right) == (all(m, left) && all(m, right)),
{
    let xs = left + right;
    if all(m, xs) {
        assert forall|j: int| 0 <= j < left.len() implies covered(m, #[trigger] left[j]) by {
            assert(xs[j] == left[j]);
        }
        assert forall|j: int| 0 <= j < right.len() implies covered(m, #[trigger] right[j]) by {
            assert(xs[left.len() + j] == right[j]);
        }
    }
    if all(m, left) && all(m, right) {
        assert forall|j: int| 0 <= j < xs.len() implies covered(m, #[trigger] xs[j]) by {
            if j < left.len() { assert(xs[j] == left[j]); }
            else { assert(xs[j] == right[j - left.len()]); }
        }
    }
}

// Prepared edits already establish coverage of every selected ID.
pub(crate) proof fn endpoints(m: Runs, spans: Seq<ElementSpan>)
    requires valid(spans),
        forall|j: int| 0 <= j < expand(spans).len() ==> covered(m, #[trigger] expand(spans)[j]),
    ensures forall|i: int| 0 <= i < spans.len() ==>
        covered(m, (#[trigger] spans[i]).first) && covered(m, last(spans[i])),
    decreases spans.len(),
{
    if spans.len() > 0 {
        let prior = spans.drop_last();
        let s = spans.last();
        let xs = ids(s);
        assert(expand(spans) == expand(prior) + xs);
        assert(all(m, expand(spans)));
        concat(m, expand(prior), xs);
        assert(all(m, expand(prior)) && all(m, xs));
        assert(valid(prior)) by {
            assert forall|i: int| 0 <= i < prior.len() implies #[trigger] prior[i] == spans[i] by {}
        }
        endpoints(m, prior);
        assert(s.first.character <= s.last);
        assert(xs[0] == s.first && xs[xs.len() - 1] == last(s));
        assert(covered(m, s.first) && covered(m, last(s)));
        assert forall|i: int| 0 <= i < spans.len() implies
            covered(m, (#[trigger] spans[i]).first) && covered(m, last(spans[i])) by {
            if i < prior.len() { assert(prior[i] == spans[i]); }
            else { assert(spans[i] == s); }
        }
    }
}

pub(crate) proof fn expanded(
    m: Runs, log: Log, index: Map<OperationId, usize>, spans: Seq<ElementSpan>,
)
    requires agreement(m, log, index), valid(spans),
    ensures (forall|i: int| 0 <= i < spans.len() ==>
            covered(m, (#[trigger] spans[i]).first) && covered(m, last(spans[i]))) ==
        (forall|j: int| 0 <= j < expand(spans).len() ==> covered(m, #[trigger] expand(spans)[j])),
    decreases spans.len(),
{
    if all(m, expand(spans)) { endpoints(m, spans); }
    if spans.len() > 0 && ends(m, spans) {
        let prior = spans.drop_last();
        let s = spans.last();
        assert forall|i: int| 0 <= i < prior.len() implies #[trigger] prior[i] == spans[i] by {}
        assert(valid(prior));
        assert(ends(m, prior));
        expanded(m, log, index, prior);
        span(m, log, index, s);
        concat(m, expand(prior), ids(s));
    }
}
}
