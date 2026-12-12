use crate::element::{OperationId, compare};
use std::cmp::Ordering;
use vstd::prelude::*;
use vstd::std_specs::cmp::{OrdSpec, PartialOrdSpec, PartialEqSpec};
use vstd::laws_cmp::*;
verus! {
pub(crate) proof fn suffix_laws(a: OperationId, b: OperationId, c: OperationId, i: int)
    requires 0 <= i <= 16,
    ensures
        (compare(a, b, i) == Ordering::Equal) == (a.sequence == b.sequence && a.operation == b.operation
            && forall|j: int| i <= j < 16 ==> a.writer[j] == b.writer[j]),
        (compare(a, b, i) == Ordering::Less) == (compare(b, a, i) == Ordering::Greater),
        compare(a, b, i) == Ordering::Less && compare(b, c, i) == Ordering::Less ==> compare(a, c, i) == Ordering::Less,
    decreases 16-i,
{
    if i < 16 {
        suffix_laws(a, b, c, i+1);
        if compare(a, b, i) == Ordering::Equal {
            assert forall|j: int| i <= j < 16 implies a.writer[j] == b.writer[j] by {
                if j == i { assert(a.writer[i] == b.writer[i]); }
            }
        }
    }
}

pub(crate) proof fn pair(a: OperationId, b: OperationId)
    ensures a.eq_spec(&b) == (a == b), (a.cmp_spec(&b) == Ordering::Equal) == (a == b),
        (a.cmp_spec(&b) == Ordering::Less) == (b.cmp_spec(&a) == Ordering::Greater),
{
    suffix_laws(a, b, b,0);
    if a.eq_spec(&b) || a.cmp_spec(&b) == Ordering::Equal {
        assert(a.writer =~= b.writer);
    }
}

pub(crate) proof fn order_laws()
    ensures obeys_cmp::<OperationId>(), obeys_cmp_concrete_eq::<OperationId>(),
{
    reveal(vstd::laws_eq::obeys_eq_spec_properties);
    reveal(obeys_cmp_partial_ord);
    reveal(obeys_cmp_ord);
    reveal(obeys_partial_cmp_spec_properties);
    assert forall|a: OperationId, b: OperationId| #![trigger a.eq_spec(&b)] #![trigger a.cmp_spec(&b)]
        #![trigger a.partial_cmp_spec(&b)]
        (a.eq_spec(&b) == (a == b)) && ((a.cmp_spec(&b) == Ordering::Equal) == (a == b))
        && ((a.cmp_spec(&b) == Ordering::Less) == (b.cmp_spec(&a) == Ordering::Greater)) by {
        pair(a, b);
    }
    assert forall|a: OperationId, b: OperationId, c: OperationId|
        #[trigger] a.partial_cmp_spec(&b) == Some(Ordering::Less)
        && #[trigger] b.partial_cmp_spec(&c) == Some(Ordering::Less)
        implies a.partial_cmp_spec(&c) == Some(Ordering::Less) by {
        suffix_laws(a, b, c,0);
    }
    assert forall|a: OperationId, b: OperationId, c: OperationId|
        #[trigger] a.partial_cmp_spec(&b) == Some(Ordering::Greater)
        && #[trigger] b.partial_cmp_spec(&c) == Some(Ordering::Greater)
        implies a.partial_cmp_spec(&c) == Some(Ordering::Greater) by {
        pair(b, a);
        pair(c, b);
        pair(c, a);
        suffix_laws(c, b, a,0);
    }
    assert(vstd::laws_eq::obeys_eq_spec_properties::<OperationId>());
    assert(obeys_partial_cmp_spec_properties::<OperationId>());
}
}
