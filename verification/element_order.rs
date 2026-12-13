use crate::element::ElementId;
use crate::operation_order::{pair, suffix_laws};
use std::cmp::Ordering;
use vstd::laws_cmp::*;
use vstd::prelude::*;
use vstd::std_specs::cmp::{OrdSpec, PartialOrdSpec, PartialEqSpec};

verus! {
pub open spec fn compare_ids(a: ElementId, b: ElementId) -> Ordering {
    match crate::element::compare(a.insertion, b.insertion, 0) {
        Ordering::Equal => if a.character < b.character { Ordering::Less }
            else if a.character > b.character { Ordering::Greater }
            else { Ordering::Equal },
        order => order,
    }
}

impl vstd::std_specs::cmp::OrdSpecImpl for ElementId {
    open spec fn obeys_cmp_spec() -> bool { true }
    open spec fn cmp_spec(&self, other: &Self) -> Ordering { compare_ids(*self, *other) }
}

impl vstd::std_specs::cmp::PartialOrdSpecImpl for ElementId {
    open spec fn obeys_partial_cmp_spec() -> bool { true }
    open spec fn partial_cmp_spec(&self, other: &Self) -> Option<Ordering> {
        Some(compare_ids(*self, *other))
    }
}

pub(crate) proof fn same_insertion(a: ElementId, b: ElementId)
    requires a.insertion == b.insertion,
    ensures
        (a.cmp_spec(&b) == Ordering::Greater) == (a.character > b.character),
        (a.cmp_spec(&b) == Ordering::Less) == (a.character < b.character),
        (a.cmp_spec(&b) == Ordering::Equal) == (a.character == b.character),
{
    pair(a.insertion, b.insertion);
}

proof fn transitive(a: ElementId, b: ElementId, c: ElementId)
    requires a.cmp_spec(&b) == Ordering::Less, b.cmp_spec(&c) == Ordering::Less,
    ensures a.cmp_spec(&c) == Ordering::Less,
{
    pair(a.insertion, b.insertion);
    pair(b.insertion, c.insertion);
    suffix_laws(a.insertion, b.insertion, c.insertion, 0);
}

pub(crate) proof fn order_laws()
    ensures obeys_cmp::<ElementId>(), obeys_cmp_concrete_eq::<ElementId>(),
{
    reveal(vstd::laws_eq::obeys_eq_spec_properties);
    reveal(obeys_cmp_partial_ord);
    reveal(obeys_cmp_ord);
    reveal(obeys_partial_cmp_spec_properties);
    assert forall|a: ElementId, b: ElementId| #![trigger a.cmp_spec(&b)] #![trigger a.partial_cmp_spec(&b)]
        (a.eq_spec(&b) == (a == b)) && ((a.cmp_spec(&b) == Ordering::Equal) == (a == b))
        && ((a.cmp_spec(&b) == Ordering::Less) == (b.cmp_spec(&a) == Ordering::Greater)) by {
        pair(a.insertion, b.insertion);
        pair(b.insertion, a.insertion);
    }
    assert forall|a: ElementId, b: ElementId, c: ElementId|
        #[trigger] a.partial_cmp_spec(&b) == Some(Ordering::Less)
        && #[trigger] b.partial_cmp_spec(&c) == Some(Ordering::Less)
        implies a.partial_cmp_spec(&c) == Some(Ordering::Less) by {
        transitive(a, b, c);
    }
    assert forall|a: ElementId, b: ElementId, c: ElementId|
        #[trigger] a.partial_cmp_spec(&b) == Some(Ordering::Greater)
        && #[trigger] b.partial_cmp_spec(&c) == Some(Ordering::Greater)
        implies a.partial_cmp_spec(&c) == Some(Ordering::Greater) by {
        transitive(c, b, a);
    }
    assert(vstd::laws_eq::obeys_eq_spec_properties::<ElementId>());
    assert(obeys_partial_cmp_spec_properties::<ElementId>());
}
}
