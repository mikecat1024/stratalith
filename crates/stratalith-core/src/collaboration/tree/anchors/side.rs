use crate::{Affinity, NodeId, NodeKind, TextBlockPosition};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[derive(Clone, Copy, Debug, PartialEq)]
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
pub(super) enum Side {
    Before,
    After,
}

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
pub(super) enum Address {
    Character {
        index: usize,
        side: Side,
        at_edge: bool,
    },
    Boundary(Side),
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires replicated(*kind) && len > 0 ==> offset <= len,
    ensures ({
        let upstream = p.affinity == Affinity::Upstream;
        match r {
            Address::Character { index, side, at_edge } => {
                &&& replicated(*kind) && index < len
                &&& index + (if side == Side::After { 1int } else { 0int }) == offset
                &&& at_edge == (if upstream { offset == 0 } else { offset == len })
                &&& !at_edge ==> (side == Side::After) == upstream
                &&& at_edge && side == Side::Before ==> offset == 0
                &&& at_edge && side == Side::After ==> offset == len
            },
            Address::Boundary(side) => {
                &&& replicated(*kind) ==> len == 0
                &&& (side == Side::Before) == if local == p.block || replicated(*kind) {
                    upstream
                } else { offset == 0 }
            },
        }
    }),
))]
pub(super) fn address(
    p: TextBlockPosition,
    local: NodeId,
    kind: &NodeKind,
    offset: usize,
    len: usize,
) -> Address {
    let upstream = matches!(p.affinity, Affinity::Upstream);
    let text = supports_replicated_text(kind);
    if text && len > 0 {
        // Upstream tracks the preceding scalar and downstream the following
        // one. At an outer edge track the only adjacent scalar.
        let at_edge = if upstream { offset == 0 } else { offset == len };
        let (index, side) = if upstream != at_edge {
            (offset - 1, Side::After)
        } else {
            (offset, Side::Before)
        };
        Address::Character {
            index,
            side,
            at_edge,
        }
    } else {
        let empty = local == p.block || text;
        let after = if empty { !upstream } else { offset != 0 };
        Address::Boundary(if after { Side::After } else { Side::Before })
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == (if side == Side::Before { start } else { end }),
))]
pub(super) fn pick(side: Side, start: usize, end: usize) -> usize {
    match side {
        Side::Before => start,
        Side::After => end,
    }
}

#[cfg(verus_keep_ghost)]
verus! {
pub(super) open spec fn replicated(kind: NodeKind) -> bool {
    matches!(kind, NodeKind::Text(_) | NodeKind::Code(_) | NodeKind::CodeBlock(_))
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == replicated(*kind)))]
pub(super) fn supports_replicated_text(kind: &NodeKind) -> bool {
    matches!(
        kind,
        NodeKind::Text(_) | NodeKind::Code(_) | NodeKind::CodeBlock(_)
    )
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires start.offset + local <= usize::MAX,
    ensures r.block == start.block, r.offset == start.offset + local, r.affinity == affinity,
))]
pub(super) fn compose(
    start: TextBlockPosition,
    local: usize,
    affinity: Affinity,
) -> TextBlockPosition {
    TextBlockPosition {
        block: start.block,
        offset: start.offset + local,
        affinity,
    }
}
