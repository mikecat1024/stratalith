use crate::attachment::candidate;
use crate::element::{self, ElementId, ElementSpan};
use crate::registration::covered;
use crate::run::Run;
use crate::run_map::{Runs, apart, layout, owner};
use crate::visible_index::{selected, separated};
use std::cmp::Ordering;
use std::collections::BTreeMap;
use vstd::{prelude::*, std_specs::btree::btree_map_wf, std_specs::cmp::OrdSpec};

verus! {
type Tree = BTreeMap<ElementId, Run>;
type Entry = Option<(ElementId, usize)>;

#[verifier::prophetic]
pub(crate) open spec fn search<F: Fn(&Tree, ElementId) -> Entry>(read: F) -> bool {
    forall|m: &Tree, id: ElementId| btree_map_wf(m) && layout(m@) ==> {
        &&& #[trigger] read.requires((m, id))
        &&& forall|entry: Entry| #[trigger] read.ensures((m, id), entry) ==> candidate(m@, id, entry)
    }
}

// Use the map's ordering, including when the key belongs to a different insertion.
pub(crate) open spec fn within(k: ElementId, first: ElementId, last: ElementId) -> bool {
    first.cmp_spec(&k) != Ordering::Greater && k.cmp_spec(&last) != Ordering::Greater
}

proof fn interval(k: ElementId, first: ElementId, last: ElementId)
    requires first.insertion == last.insertion,
    ensures within(k, first, last) == selected(k, first, last),
{
    crate::operation_order::pair(first.insertion, k.insertion);
    crate::operation_order::pair(k.insertion, first.insertion);
    if k.insertion == first.insertion {
        crate::element_order::same_insertion(first, k);
        crate::element_order::same_insertion(k, last);
    }
}

proof fn boundary(m: Runs, cut: ElementId, k: ElementId)
    requires layout(m), m.contains_key(k), covered(m, cut) ==> m.contains_key(cut),
    ensures separated(k, m[k].len, cut),
{
    if !separated(k, m[k].len, cut) {
        assert(owner(m, k, cut));
        assert(covered(m, cut));
        assert(apart(k, m[k].len, cut, m[cut].len));
        assert(crate::run::valid(cut, m[cut]));
    }
}

pub(crate) open spec fn aligned(m: Runs, span: ElementSpan, last: ElementId) -> bool {
    &&& last.insertion == span.first.insertion && last.character == span.last
    &&& forall|k: ElementId, id: ElementId| #[trigger] owner(m, k, id) ==>
        within(k, span.first, last) == element::ids(span).contains(id)
}

pub(crate) proof fn exact(m: Runs, span: ElementSpan, last: ElementId, next: Option<ElementId>)
    requires layout(m), span.first.character <= span.last,
        last.insertion == span.first.insertion, last.character == span.last,
        next.is_some() == (span.last < u32::MAX),
        next.is_some() ==> next.unwrap().insertion == last.insertion
            && next.unwrap().character == last.character + 1,
        covered(m, span.first) ==> m.contains_key(span.first),
        next.is_some() && covered(m, next.unwrap()) ==> m.contains_key(next.unwrap()),
    ensures aligned(m, span, last),
{
    assert forall|k: ElementId, id: ElementId| #[trigger] owner(m, k, id) implies
        within(k, span.first, last) == element::ids(span).contains(id) by {
        boundary(m, span.first, k);
        if let Some(cut) = next { boundary(m, cut, k); }
        interval(k, span.first, last);
        let ids = element::ids(span);
        if within(k, span.first, last) {
            let i = id.character - span.first.character;
            assert(0 <= i < ids.len());
            assert(ids[i] == id);
        } else if ids.contains(id) {
            let i = choose|i: int| 0 <= i < ids.len() && ids[i] == id;
            assert(span.first.character <= id.character <= span.last);
            assert(false);
        }
    }
}
}
