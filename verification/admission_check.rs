use crate::admission::{self, ApplyError, decision, reads, remaining, span_check, stable};
use crate::admission_lookup::lookup;
use crate::element::{self, ElementId, ElementSpan, OperationId};
use crate::record_index;
use crate::registration::covered;
use crate::run::Run;
use crate::run_map::{Runs, layout};
use std::collections::BTreeMap;
use vstd::{prelude::*, std_specs::btree::btree_map_wf};

verus! {
type Tree = BTreeMap<ElementId, Run>;
type Entry = Option<(ElementId, usize)>;
type Index = BTreeMap<OperationId, usize>;

pub(crate) open spec fn accepted(
    m: Runs, after: Option<ElementId>, spans: Seq<ElementSpan>, n: nat,
) -> bool {
    &&& n <= u32::MAX as int + 1
    &&& n > 0 && after.is_some() ==> covered(m, after.unwrap())
    &&& element::valid(spans)
    &&& forall|i: int| 0 <= i < spans.len() ==> {
        let span = #[trigger] spans[i];
        &&& covered(m, span.first)
        &&& covered(m, ElementId { insertion: span.first.insertion, character: span.last })
    }
}

proof fn spans_ok(
    m: Runs, op: OperationId, spans: Seq<ElementSpan>, i: int, known: admission::Known,
)
    requires 0 <= i <= spans.len(),
    ensures remaining(op, spans, i, |id| covered(m, id), known).is_ok() ==
        (forall|j: int| i <= j < spans.len() ==> {
            let span = #[trigger] spans[j];
            &&& span.first.character <= span.last
            &&& covered(m, span.first)
            &&& covered(m, ElementId { insertion: span.first.insertion, character: span.last })
        }),
    decreases spans.len() - i,
{
    if i < spans.len() {
        spans_ok(m, op, spans, i + 1, known);
        let s = spans[i];
        assert(span_check(op, s, |id| covered(m, id), known).is_ok() ==
            (s.first.character <= s.last && covered(m, s.first)
                && covered(m, ElementId { insertion: s.first.insertion, character: s.last })));
    }
}

pub(crate) proof fn criteria(
    m: Runs, op: OperationId, after: Option<ElementId>, spans: Seq<ElementSpan>, n: nat, known: admission::Known,
)
    ensures ({
        let result = decision(op, after, spans, n, |id| covered(m, id), known);
        &&& result.is_ok() == accepted(m, after, spans, n)
        &&& result.is_ok() ==> result.unwrap() == if n == 0 { None } else { after }
    }),
{
    spans_ok(m, op, spans, 0, known);
}

// Use the same membership and history lookups as the replacement callback.
// The map predecessor returned by the standard library is the external input.
pub(crate) fn validate<R, F: Fn(&Tree, ElementId) -> Entry + Copy>(
    runs: &Tree, index: &Index, records: &[R], read: F, op: OperationId,
    after: Option<ElementId>, spans: &[ElementSpan], text: &str,
) -> (result: Result<Option<ElementId>, ApplyError>)
    requires btree_map_wf(runs), layout(runs@), lookup(read),
        record_index::valid(index, records.len() as int),
    ensures result == decision(op, after, spans@, text@.len(),
            |id| covered(runs@, id), |key| index@.contains_key(key)),
        result.is_ok() == accepted(runs@, after, spans@, text@.len()),
        result.is_ok() ==> result.unwrap() == if text@.len() == 0 { None } else { after },
{
    let has = |id: ElementId| -> (r: bool)
        requires btree_map_wf(runs), layout(runs@), lookup(read),
        ensures r == covered(runs@, id),
    { crate::run::covers(runs, id, read) };
    let known = |key: OperationId| -> (r: bool)
        requires record_index::valid(index, records.len() as int),
        ensures r == index@.contains_key(key),
    { record_index::lookup(index, records, &key).is_some() };
    proof {
        assert forall|id: ElementId| {
            &&& #[trigger] has.requires((id,))
            &&& reads(has)(id) == covered(runs@, id)
            &&& forall|v: bool| has.ensures((id,), v) ==> reads(has)(id) == v
        } by {
            assert(has.ensures((id,), covered(runs@, id)));
        }
        assert forall|key: OperationId| {
            &&& #[trigger] known.requires((key,))
            &&& reads(known)(key) == index@.contains_key(key)
            &&& forall|v: bool| known.ensures((key,), v) ==> reads(known)(key) == v
        } by {
            assert(known.ensures((key,), index@.contains_key(key)));
        }
        assert(stable(has) && stable(known));
        assert(reads(has) =~= (|id| covered(runs@, id)));
        assert(reads(known) =~= (|key| index@.contains_key(key)));
        criteria(runs@, op, after, spans@, text@.len(), reads(known));
    }
    admission::replace(op, after, spans, text, has, known)
}
}
