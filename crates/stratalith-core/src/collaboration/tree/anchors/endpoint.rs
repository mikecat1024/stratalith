use super::{ElementId, OperationId, side::{Address, Side}};
use crate::{Affinity, NodeId, TextBlockPosition};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
#[cfg_attr(verus_keep_ghost, derive(vstd::prelude::Structural))]
#[derive(Clone, Copy, Debug, PartialEq)]
pub(super) enum Target {
    Character {
        node: OperationId,
        id: ElementId,
        side: Side,
        at_edge: bool,
    },
    Boundary {
        node: OperationId,
        side: Side,
    },
}

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
#[cfg_attr(verus_keep_ghost, derive(vstd::prelude::Structural))]
#[derive(Clone, Copy, Debug, PartialEq)]
pub(crate) struct Anchor {
    pub(super) block: OperationId,
    pub(super) target: Target,
}

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
#[cfg_attr(verus_keep_ghost, derive(vstd::prelude::Structural))]
#[derive(Clone, Copy, Debug, PartialEq)]
pub(crate) struct SessionId(pub(super) usize);

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
impl SessionId {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r.is_none() == (current == usize::MAX),
            r.is_some() ==> current < r.unwrap() && r.unwrap() == current + 1,
    ))]
    pub(super) fn successor(current: usize) -> Option<usize> {
        current.checked_add(1)
    }
}

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
#[cfg_attr(verus_keep_ghost, derive(vstd::prelude::Structural))]
#[derive(Clone, Copy, Debug, PartialEq)]
pub(crate) struct Endpoint {
    pub(crate) session: SessionId,
    pub(crate) anchor: Anchor,
    pub(crate) affinity: Affinity,
}

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
impl Anchor {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires match address {
            Address::Character { index, .. } => at.requires((index,))
                && forall|id: Option<ElementId>| #[trigger] at.ensures((index,), id) ==> id.is_some(),
            Address::Boundary(_) => true,
        },
        ensures r.block == block, match (address, r.target) {
            (Address::Character { index, side, at_edge },
                Target::Character { node: n, id, side: s, at_edge: e }) => {
                n == node && s == side && at_edge == e && at.ensures((index,), Some(id))
            },
            (Address::Boundary(side), Target::Boundary { node: n, side: s }) => n == node && s == side,
            _ => false,
        },
    ))]
    pub(super) fn bind<F: Fn(usize) -> Option<ElementId>>(
        block: OperationId,
        node: OperationId,
        address: Address,
        at: F,
    ) -> Self {
        let target = match address {
            Address::Character {
                index,
                side,
                at_edge,
            } => Target::Character {
                node,
                id: at(index).expect("live scalar"),
                side,
                at_edge,
            },
            Address::Boundary(side) => Target::Boundary { node, side },
        };
        Self { block, target }
    }
}

impl Endpoint {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r.block == location.0, r.offset == location.1, r.affinity == self.affinity,
    ))]
    pub(crate) fn at(self, location: (NodeId, usize)) -> TextBlockPosition {
        TextBlockPosition {
            block: location.0,
            offset: location.1,
            affinity: self.affinity,
        }
    }
}
