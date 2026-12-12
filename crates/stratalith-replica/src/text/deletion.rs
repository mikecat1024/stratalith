use super::cut;
use super::element::{self, ElementId, ElementSpan, OperationId};
use super::run::Run;
use std::collections::BTreeMap;
#[cfg(verus_keep_ghost)]
use crate::{
    attachment::{candidate, forest},
    attachment_values::{preserves, retained},
    mark_bounds::{aligned, exact, search},
    registration::covered,
    scalar_order::full,
    run_map::{layout, owner},
};
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, std_specs::btree::*};

type Tree = BTreeMap<ElementId, Run>;
type Entry = Option<(ElementId, usize)>;

#[cfg_attr(verus_keep_ghost, verus_spec(next =>
    requires btree_map_wf(old(runs)), layout(old(runs)@), search(read),
    ensures btree_map_wf(final(runs)), layout(final(runs)@),
        preserves(old(runs)@, final(runs)@),
        next.is_some() == (last.character < u32::MAX),
        next.is_some() ==> next.unwrap().insertion == last.insertion
            && next.unwrap().character == last.character + 1,
        next.is_some() && covered(final(runs)@, next.unwrap()) ==> final(runs)@.contains_key(next.unwrap()),
        forall|roots: Seq<ElementId>| #[trigger] forest(old(runs)@, roots) ==>
            forest(final(runs)@, roots) && full(old(runs)@, roots) == full(final(runs)@, roots),
        forall|id: ElementId| #![trigger covered(old(runs)@, id)] #![trigger covered(final(runs)@, id)]
            covered(old(runs)@, id) == covered(final(runs)@, id),
        forall|k: ElementId| #[trigger] old(runs)@.contains_key(k) ==> final(runs)@.contains_key(k),
))]
pub(super) fn split_after<F: Fn(&Tree, ElementId) -> Entry>(
    runs: &mut Tree, last: ElementId, read: F,
) -> Option<ElementId> {
    let next = element::successor(last);
    if let Some(id) = next {
        let entry = read(runs, id);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(read.requires((&*runs, id)));
            assert(read.ensures((&*runs, id), entry));
            assert(candidate(runs@, id, entry));
        }
        cut::split_at(runs, id, entry);
    } else {
        #[cfg(verus_keep_ghost)]
        proof! {
            let m = runs@;
            assert forall|k: ElementId, id: ElementId| #[trigger] owner(m, k, id) implies
                exists|q: ElementId| #[trigger] retained(m, k, m, q, id) by {
                assert(retained(m, k, m, k, id));
            }
        }
    }
    next
}

// Both endpoints may start in one run. Search again after the first split.
#[cfg_attr(verus_keep_ghost, verus_spec(last =>
    requires btree_map_wf(old(runs)), layout(old(runs)@), search(read),
        span.first.character <= span.last,
    ensures btree_map_wf(final(runs)), layout(final(runs)@),
        preserves(old(runs)@, final(runs)@), aligned(final(runs)@, *span, last),
        forall|id: ElementId| #![trigger covered(old(runs)@, id)] #![trigger covered(final(runs)@, id)]
            covered(old(runs)@, id) == covered(final(runs)@, id),
        forall|roots: Seq<ElementId>| #[trigger] forest(old(runs)@, roots) ==>
            crate::mark_path::isolated(old(runs)@, final(runs)@, roots, *span, last),
))]
pub(super) fn isolate<F: Fn(&Tree, ElementId) -> Entry>(
    runs: &mut Tree, span: &ElementSpan, read: F,
) -> ElementId {
    let entry = read(runs, span.first);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(read.requires((&*runs, span.first)));
        assert(read.ensures((&*runs, span.first), entry));
        assert(candidate(runs@, span.first, entry));
    }
    cut::split_at(runs, span.first, entry);
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost middle = runs@; }
    let last = span.last_id();
    let _next = split_after(runs, last, read);
    #[cfg(verus_keep_ghost)]
    proof! {
        crate::attachment_values::compose(old(runs)@, middle, runs@);
        exact(runs@, *span, last, _next);
    }
    last
}

#[cfg(verus_keep_ghost)]
verus! {
pub(super) open spec fn marked(a: Run, b: Run, op: OperationId) -> bool {
    &&& b == (Run { deletions: b.deletions, ..a })
    &&& btree_set_wf(&b.deletions)
    &&& b.deletions@ == a.deletions@.insert(op)
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(
    requires btree_set_wf(&old(run).deletions),
    ensures marked(*old(run), *final(run), operation),
))]
pub(super) fn mark(run: &mut Run, operation: OperationId) {
    let _fresh = run.deletions.insert(operation);
    #[cfg(verus_keep_ghost)]
    proof! {
        crate::operation_order::order_laws();
        lemma_btree_set_insert_ensures_if_obeys_cmp_concrete_eq(
            &old(run).deletions, &run.deletions, operation, _fresh);
    }
}
