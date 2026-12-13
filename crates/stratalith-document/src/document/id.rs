/// Identifies a node within its document, including when undo restores it.
#[cfg_attr(verus_keep_ghost, derive(vstd::prelude::Structural))]
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
pub struct NodeId(pub(super) u64);

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r.is_some() == (*old(next) < u64::MAX),
        r.is_some() ==> r.unwrap().0 == *old(next) && *final(next) == *old(next) + 1,
        r.is_none() ==> *final(next) == *old(next),
))]
pub(super) fn issue(next: &mut u64) -> Option<NodeId> {
    let id = NodeId(*next);
    *next = next.checked_add(1)?;
    Some(id)
}
