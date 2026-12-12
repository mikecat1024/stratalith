use crate::{NodeId, coordinates};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// Chooses which side of an inline boundary a position belongs to.
///
/// # Examples
///
/// At the boundary in `Hello **world**`, offset 6 can resolve to the end of
/// `"Hello "` or the start of the bold `"world"`.
///
/// ```
/// use stratalith_core::builder::{document, paragraph, strong, text};
/// use stratalith_core::{Affinity, BlockPosition};
///
/// let (mut plain, mut world) = (None, None);
/// let doc = document([paragraph([
///     text("Hello ").capture(&mut plain),
///     strong([text("world").capture(&mut world)]),
/// ])]).unwrap();
///
/// let boundary = BlockPosition { block: doc.blocks()[0], offset: 6, affinity: Affinity::Upstream };
/// let upstream = boundary.to_node_position(&doc).unwrap();
/// let downstream = BlockPosition {
///     affinity: Affinity::Downstream,
///     ..boundary
/// }.to_node_position(&doc).unwrap();
///
/// assert_eq!((upstream.node(), upstream.node_offset()), (plain.unwrap(), 6));
/// assert_eq!((downstream.node(), downstream.node_offset()), (world.unwrap(), 0));
/// ```
#[derive(Clone, Copy, Debug, PartialEq)]
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
pub enum Affinity {
    Upstream,
    Downstream,
}

/// A position measured from the start of a text-bearing block.
///
/// Cursor-position-based lengths count one unit per Unicode scalar value in text.
/// Breaks and images occupy one unit each. Image descriptions do not add units.
/// Inline HTML is an opaque one-unit object. Combining sequences and emoji
/// sequences may occupy multiple units. The host handles grapheme navigation.
///
/// # Examples
///
/// The position after `😀` in `A😀B` is two Unicode scalar values from the
/// start of the block. The corresponding node offset is also two.
///
/// ```
/// use stratalith_core::builder::{document, paragraph, text};
/// use stratalith_core::{Affinity, BlockPosition};
///
/// let mut content = None;
/// let doc = document([paragraph([text("A😀B").capture(&mut content)])]).unwrap();
///
/// let position = BlockPosition { block: doc.blocks()[0], offset: 2, affinity: Affinity::Downstream };
/// let node_position = position.to_node_position(&doc).unwrap();
///
/// assert_eq!(node_position.node(), content.unwrap());
/// assert_eq!(node_position.node_offset(), 2);
/// ```
#[derive(Clone, Copy, Debug, PartialEq)]
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
pub struct BlockPosition {
    pub block: NodeId,
    pub offset: usize,
    pub affinity: Affinity,
}

/// Ordered block-coordinate changes.
///
/// Offsets use the units defined by [`BlockPosition`]. An insertion's `len` is
/// the cursor-position-based length of the inserted text.
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
pub enum Change {
    Insert {
        block: NodeId,
        offset: usize,
        len: usize,
    },
    Delete {
        block: NodeId,
        start: usize,
        end: usize,
    },
    Split {
        left: NodeId,
        right: NodeId,
        offset: usize,
    },
    Join {
        left: NodeId,
        right: NodeId,
        offset: usize,
    },
    RemoveBlock {
        block: NodeId,
        into: BlockPosition,
    },
}

#[cfg(verus_keep_ghost)]
verus! {
pub(crate) open spec fn step(p: BlockPosition, c: Change) -> (NodeId, int) {
    let x = p.offset as int;
    let follows = |at: usize| x > at || (x == at && p.affinity == Affinity::Downstream);
    match c {
        Change::Insert { block, offset, len } if p.block == block && follows(offset)
            => (block, x + len),
        Change::Delete { block, start, end } if p.block == block && x > start
            => (block, if x <= end { start as int } else { x - end + start }),
        Change::Split { left, right, offset } if p.block == left && follows(offset)
            => (right, x - offset),
        Change::Join { left, right, offset } if p.block == right => (left, x + offset),
        Change::RemoveBlock { block, into } if p.block == block => (into.block, into.offset as int),
        _ => (p.block, x),
    }
}

pub(crate) open spec fn valid(p: BlockPosition, c: Change) -> bool {
    match c {
        Change::Insert { block, len, .. } => p.block != block || p.offset + len <= usize::MAX,
        Change::Delete { start, end, .. } => start <= end,
        Change::Join { right, offset, .. } => p.block != right || p.offset + offset <= usize::MAX,
        _ => true,
    }
}

pub(crate) open spec fn prefix(cs: Seq<Change>, initial: BlockPosition, n: int) -> BlockPosition
    decreases n
{
    if n <= 0 { initial } else {
        let next = step(prefix(cs, initial, n - 1), cs[n - 1]);
        BlockPosition { block: next.0, offset: next.1 as usize, affinity: initial.affinity }
    }
}

pub(crate) open spec fn admissible(cs: Seq<Change>, initial: BlockPosition) -> bool {
    forall|i: int| 0 <= i < cs.len() ==> #[trigger] valid(prefix(cs, initial, i), cs[i])
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires valid(initial, *change),
    ensures (r.block, r.offset as int) == step(initial, *change), r.affinity == initial.affinity,
))]
fn apply_one(initial: BlockPosition, change: &Change) -> BlockPosition {
    let mut pos = initial;
    let downstream = matches!(pos.affinity, Affinity::Downstream);
    match *change {
        Change::Insert { block, offset, len } if pos.block == block => {
            pos.offset = coordinates::insert(pos.offset, offset, len, downstream);
        }
        Change::Delete { block, start, end } if pos.block == block => {
            pos.offset = coordinates::delete(pos.offset, start, end);
        }
        Change::Split {
            left,
            right,
            offset,
        } if pos.block == left => {
            let (move_right, offset) = coordinates::split(pos.offset, offset, downstream);
            if move_right {
                pos.block = right;
            }
            pos.offset = offset;
        }
        Change::Join {
            left,
            right,
            offset,
        } if pos.block == right => {
            pos.block = left;
            pos.offset = coordinates::join(pos.offset, offset);
        }
        Change::RemoveBlock { block, into } if pos.block == block => {
            pos.block = into.block;
            pos.offset = into.offset;
        }
        _ => {}
    }
    pos
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires admissible(changes@, initial),
    ensures r == prefix(changes@, initial, changes@.len() as int), r.affinity == initial.affinity,
))]
pub(crate) fn apply(changes: &[Change], initial: BlockPosition) -> BlockPosition {
    let mut pos = initial;
    let mut i = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= changes.len(),
            admissible(changes@, initial),
            pos == prefix(changes@, initial, i as int),
            pos.affinity == initial.affinity,
        decreases changes.len() - i,
    ))]
    while i < changes.len() {
        pos = apply_one(pos, &changes[i]);
        i += 1;
    }
    pos
}
