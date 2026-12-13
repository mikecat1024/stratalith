use super::OperationId;
use std::cmp::Ordering;
#[cfg(verus_keep_ghost)]
use vstd::{
    laws_cmp::*,
    prelude::*,
    std_specs::cmp::{OrdSpec, PartialEqSpec, PartialOrdSpec},
};

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[cfg_attr(verus_keep_ghost, derive(vstd::prelude::Structural))]
pub(crate) struct Writer(pub(crate) [u8; 16]);

#[cfg(verus_keep_ghost)]
verus! {
pub(crate) open spec fn key(w: [u8; 16]) -> OperationId {
    OperationId { writer: w, sequence: 0, operation: 0 }
}

impl vstd::std_specs::cmp::PartialEqSpecImpl for Writer {
    open spec fn obeys_eq_spec() -> bool { true }
    closed spec fn eq_spec(&self, other: &Self) -> bool {
        PartialEqSpec::eq_spec(&self.0, &other.0)
    }
}

impl vstd::std_specs::cmp::OrdSpecImpl for Writer {
    open spec fn obeys_cmp_spec() -> bool { true }
    closed spec fn cmp_spec(&self, other: &Self) -> Ordering {
        OrdSpec::cmp_spec(&key(self.0), &key(other.0))
    }
}

impl vstd::std_specs::cmp::PartialOrdSpecImpl for Writer {
    open spec fn obeys_partial_cmp_spec() -> bool { true }
    closed spec fn partial_cmp_spec(&self, other: &Self) -> Option<Ordering> {
        PartialOrdSpec::partial_cmp_spec(&key(self.0), &key(other.0))
    }
}

pub(crate) proof fn order_laws()
    ensures
        obeys_cmp::<Writer>(), obeys_cmp_concrete_eq::<Writer>(),
        forall|a: Writer, b: Writer| #[trigger] a.cmp_spec(&b) == key(a.0).cmp_spec(&key(b.0)),
{
    crate::operation_order::order_laws();
    reveal(vstd::laws_eq::obeys_eq_spec_properties);
    reveal(obeys_cmp_partial_ord);
    reveal(obeys_cmp_ord);
    reveal(obeys_partial_cmp_spec_properties);
    assert forall|a: Writer, b: Writer| #![trigger a.eq_spec(&b)] #![trigger a.cmp_spec(&b)]
        #![trigger a.partial_cmp_spec(&b)]
        (a.eq_spec(&b) == (a == b)) && ((a.cmp_spec(&b) == Ordering::Equal) == (a == b))
        && ((a.cmp_spec(&b) == Ordering::Less) == (b.cmp_spec(&a) == Ordering::Greater)) by {
        crate::operation_order::pair(key(a.0), key(b.0));
    }
    assert(vstd::laws_eq::obeys_eq_spec_properties::<Writer>());
    assert(obeys_partial_cmp_spec_properties::<Writer>());
}
}

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
impl Ord for Writer {
    fn cmp(&self, other: &Self) -> Ordering {
        OperationId {
            writer: self.0,
            sequence: 0,
            operation: 0,
        }
        .cmp(&OperationId {
            writer: other.0,
            sequence: 0,
            operation: 0,
        })
    }
}

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
impl PartialOrd for Writer {
    #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(<Writer as OrdSpec>::obeys_cmp_spec());
            assert(self.partial_cmp_spec(other) == Some(self.cmp_spec(other)));
        }
        Some(self.cmp(other))
    }
}
