use super::{NodeKind, recorded_kind, structure::Structure, walk::Site};
#[cfg(verus_keep_ghost)]
use super::{OperationId, ancestry::{Parents, ranked}};
#[cfg(verus_keep_ghost)]
use crate::kind::{accepts_child, block_kind};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {
type Rank = spec_fn(OperationId) -> nat;

pub(crate) open spec fn height(d: Rank, parent: Option<OperationId>) -> nat {
    match parent {
        None => 0nat,
        Some(id) => d(id) + 1,
    }
}

// Only the nearest link, image or block sets the context. A missing kind
// ends the available ancestry, even if its placement has already arrived.
pub(crate) open spec fn inside_link(
    links: Parents, kinds: Map<OperationId, NodeKind>, d: Rank, parent: Option<OperationId>,
) -> bool
    decreases height(d, parent),
{
    if parent.is_none() || !kinds.contains_key(parent.unwrap()) { false }
    else {
        let id = parent.unwrap();
        let k = kinds[id];
        if k is Link { true }
        else if k is Image || block_kind(k) { false }
        else {
            links.contains_key(id) && height(d, links[id]) < height(d, parent)
                && inside_link(links, kinds, d, links[id])
        }
    }
}

pub(crate) open spec fn permitted(
    s: &Structure, parent: Option<OperationId>, child: NodeKind, d: Rank,
) -> bool {
    if parent.is_some() && s.kinds@.contains_key(parent.unwrap()) {
        accepts_child(s.kinds@[parent.unwrap()], child)
            && (!(child is Link) || !inside_link(s.layout.links(), s.kinds@, d, parent))
    } else {
        block_kind(child) && !(child is ListItem)
    }
}

pub(crate) open spec fn legal(s: &Structure, site: Site, kind: NodeKind) -> bool {
    let d = choose|d: Rank| #[trigger] ranked(s.layout.links(), d);
    permitted(s, site.1, kind, d)
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires s.valid(),
    ensures r == legal(s, site, *kind),
        forall|d: Rank| #[trigger] ranked(s.layout.links(), d)
            ==> r == permitted(s, site.1, *kind, d),
))]
pub(super) fn allowed(s: &Structure, site: Site, kind: &NodeKind) -> bool {
    let mut parent = site.1;
    let mut immediate = true;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost links = s.layout.links();
        let ghost rank = choose|d: Rank| #[trigger] ranked(links, d);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            s.valid(), links == s.layout.links(), ranked(links, rank),
            legal(s, site, *kind) == permitted(s, site.1, *kind, rank),
            immediate ==> parent == site.1,
            !immediate ==> *kind is Link,
            forall|d: Rank| !immediate && #[trigger] ranked(links, d) ==>
                permitted(s, site.1, *kind, d) == !inside_link(links, s.kinds@, d, parent),
        decreases height(rank, parent),
    ))]
    loop {
        let ancestor = match parent {
            Some(id) => recorded_kind::lookup(&s.kinds, id),
            None => None,
        };
        if let Some(result) = kind.check_ancestor(ancestor, immediate) {
            return result;
        }
        let next = match parent {
            Some(id) => s.layout.parent(id).unwrap_or(None),
            None => None,
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|d: Rank| #[trigger] ranked(links, d) implies
                permitted(s, site.1, *kind, d) == !inside_link(links, s.kinds@, d, next) by {
                assert(height(d, next) < height(d, parent));
                assert(inside_link(links, s.kinds@, d, parent) == inside_link(links, s.kinds@, d, next));
            }
        }
        parent = next;
        immediate = false;
    }
}
