use crate::NodeKind;
pub(crate) use crate::payload_injective::same;
use vstd::{prelude::*, std_specs::cmp::PartialEqSpec};

verus! {
// Keeping a node in place must preserve the same fields as a snapshot.
pub(crate) proof fn fields(a: NodeKind, b: NodeKind)
    ensures NodeKind::obeys_eq_spec(), a.eq_spec(&b) == same(a, b), same(a, a),
{}
}
