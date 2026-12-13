use crate::element::OperationId;
use crate::operation_order;
use std::cmp::Ordering;
use vstd::{prelude::*, std_specs::cmp::{OrdSpec, PartialEqSpec}};

verus! {
type Stamp = (u64, OperationId);

pub(crate) open spec fn later(a: Stamp, b: Stamp) -> bool {
    a.0 > b.0 || (a.0 == b.0 && a.1.cmp_spec(&b.1) == Ordering::Greater)
}

pub(crate) proof fn pair(a: Stamp, b: Stamp)
    ensures
        Stamp::obeys_cmp_spec(), a.eq_spec(&b) == (a == b),
        (a.cmp_spec(&b) == Ordering::Greater) == later(a, b),
        (a.cmp_spec(&b) == Ordering::Less) == later(b, a),
        (a.cmp_spec(&b) == Ordering::Equal) == (a == b),
        !later(a, a), later(a, b) ==> !later(b, a),
        (!later(a, b) && !later(b, a)) == (a == b),
{
    operation_order::pair(a.1, b.1);
    operation_order::pair(b.1, a.1);
    operation_order::pair(a.1, a.1);
}

pub(crate) proof fn transitive(a: Stamp, b: Stamp, c: Stamp)
    ensures later(a, b) && later(b, c) ==> later(a, c),
{
    if a.0 == b.0 && b.0 == c.0 {
        operation_order::pair(b.1, a.1);
        operation_order::pair(c.1, b.1);
        operation_order::pair(c.1, a.1);
        operation_order::suffix_laws(c.1, b.1, a.1, 0);
    }
}
}
