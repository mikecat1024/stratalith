// The traversal stack visits the last sibling first. Store siblings in
// ascending timestamp, writer, scalar, operation and sequence order.
use super::element::{ElementId, OperationId};
use std::cmp::Ordering;
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, std_specs::cmp::OrdSpec};

pub(super) type Sibling = (ElementId, u64);

#[cfg(verus_keep_ghost)]
verus! {
pub(super) open spec fn key(id: ElementId) -> OperationId {
    OperationId { writer: id.insertion.writer, sequence: id.character as u64, operation: id.insertion.operation }
}

pub(super) open spec fn earlier(a: Sibling, b: Sibling) -> bool {
    a.1 < b.1 || (a.1 == b.1 && (key(a.0).cmp_spec(&key(b.0)) == Ordering::Less
        || (key(a.0).cmp_spec(&key(b.0)) == Ordering::Equal
            && a.0.insertion.sequence < b.0.insertion.sequence)))
}
}

// Reuse OperationId's writer-first comparison with the scalar index in
// the second field. The original sequence is the final tie breaker.
#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == key(id)))]
fn comparison_key(id: ElementId) -> OperationId {
    OperationId { sequence: id.character as u64, ..id.insertion }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == earlier(a, b)))]
pub(super) fn precedes(a: Sibling, b: Sibling) -> bool {
    if a.1 != b.1 {
        return a.1 < b.1;
    }
    match comparison_key(a.0).cmp(&comparison_key(b.0)) {
        Ordering::Less => true,
        Ordering::Greater => false,
        Ordering::Equal => a.0.insertion.sequence < b.0.insertion.sequence,
    }
}

#[cfg(verus_keep_ghost)]
verus! {
#[verifier::prophetic]
pub(super) open spec fn stamp<F: Fn(ElementId) -> u64>(read: F, id: ElementId) -> u64 {
    choose|n: u64| read.ensures((id,), n)
}

#[verifier::prophetic]
pub(super) open spec fn stable<F: Fn(ElementId) -> u64>(read: F, ids: Seq<ElementId>) -> bool {
    forall|i: int| 0 <= i < ids.len() ==> {
        let id = #[trigger] ids[i];
        &&& read.requires((id,))
        &&& forall|n: u64| read.ensures((id,), n) ==> stamp(read, id) == n
    }
}

#[verifier::prophetic]
pub(super) open spec fn ranked<F: Fn(ElementId) -> u64>(read: F, id: ElementId) -> Sibling {
    (id, stamp(read, id))
}

#[verifier::prophetic]
pub(super) open spec fn ordered<F: Fn(ElementId) -> u64>(read: F, ids: Seq<ElementId>) -> bool {
    forall|i: int, j: int| 0 <= i < j < ids.len() ==>
        earlier(ranked(read, #[trigger] ids[i]), ranked(read, #[trigger] ids[j]))
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires stable(read, ids@), ordered(read, ids@),
    ensures r <= ids.len(),
        forall|i: int| 0 <= i < ids.len() ==>
            (i < r) == earlier(ranked(read, #[trigger] ids@[i]), new),
))]
pub(super) fn position<F: Fn(ElementId) -> u64>(ids: &[ElementId], new: Sibling, read: F) -> usize {
    let mut lo = 0;
    let mut hi = ids.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            stable(read, ids@), ordered(read, ids@), lo <= hi <= ids.len(),
            forall|i: int| 0 <= i < lo ==> earlier(ranked(read, #[trigger] ids@[i]), new),
            forall|i: int| hi <= i < ids.len() ==> !earlier(ranked(read, #[trigger] ids@[i]), new),
        decreases hi - lo,
    ))]
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        let id = ids[mid];
        let time = read(id);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(time == stamp(read, id));
            assert forall|i: int| 0 <= i < ids.len() implies {
                let x = ranked(read, #[trigger] ids@[i]);
                let y = ranked(read, id);
                &&& (i < mid && earlier(y, new)) ==> earlier(x, new)
                &&& (mid < i && earlier(x, new)) ==> earlier(y, new)
            } by {
                let x = ranked(read, ids@[i]);
                let y = ranked(read, id);
                crate::sibling_order::laws(x, y, new);
                crate::sibling_order::laws(y, x, new);
            }
        }
        if precedes((id, time), new) {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    lo
}

#[cfg_attr(verus_keep_ghost, verus_spec(
    requires pos <= old(ids)@.len(),
    ensures final(ids)@ == old(ids)@.insert(pos as int, id),
))]
pub(super) fn link(ids: &mut Vec<ElementId>, pos: usize, id: ElementId) {
    ids.insert(pos, id);
}
