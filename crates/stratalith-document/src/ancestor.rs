use crate::NodeId;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

type Link = (Option<NodeId>, bool);

#[cfg(verus_keep_ghost)]
verus! {
#[verifier::prophetic]
pub(crate) open spec fn lookup<F: Fn(NodeId) -> Option<Link>>(get: F, id: NodeId) -> Option<Link> {
    choose|r: Option<Link>| get.ensures((id,), r)
}

#[verifier::prophetic]
pub(crate) open spec fn stable<F: Fn(NodeId) -> Option<Link>>(get: F) -> bool {
    &&& forall|id: NodeId| get.requires((id,))
    &&& forall|id: NodeId, r: Option<Link>| get.ensures((id,), r) ==> r == lookup(get, id)
}

#[verifier::prophetic]
pub(crate) open spec fn nearest<F: Fn(NodeId) -> Option<Link>>(
    get: F, id: NodeId, link: Link, limit: nat,
) -> Option<NodeId>
    decreases limit,
{
    if link.1 { Some(id) }
    else if limit == 0 || link.0.is_none() { None }
    else {
        let parent = link.0.unwrap();
        match lookup(get, parent) {
            None => None,
            Some(next) => nearest(get, parent, next, (limit - 1) as nat),
        }
    }
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires stable(get),
    ensures r == nearest(get, start, first, limit as nat),
))]
pub(super) fn nearest_block<F: Fn(NodeId) -> Option<Link>>(
    start: NodeId,
    first: Link,
    limit: usize,
    get: F,
) -> Option<NodeId> {
    let mut id = start;
    let mut link = first;
    let mut left = limit;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            stable(get),
            nearest(get, start, first, limit as nat) == nearest(get, id, link, left as nat),
        decreases left,
    ))]
    while !link.1 {
        if left == 0 {
            return None;
        }
        id = link.0?;
        link = get(id)?;
        left -= 1;
    }
    Some(id)
}
