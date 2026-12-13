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
/// use stratalith_document::builder::{document, paragraph, strong, text};
/// use stratalith_document::{Affinity, TextBlockPosition};
///
/// let (mut plain, mut world) = (None, None);
/// let doc = document([paragraph([
///     text("Hello ").capture(&mut plain),
///     strong([text("world").capture(&mut world)]),
/// ])]).unwrap();
///
/// let boundary = TextBlockPosition { block: doc.blocks()[0], offset: 6, affinity: Affinity::Upstream };
/// let upstream = boundary.to_node_position(&doc).unwrap();
/// let downstream = TextBlockPosition {
///     affinity: Affinity::Downstream,
///     ..boundary
/// }.to_node_position(&doc).unwrap();
///
/// assert_eq!((upstream.node(), upstream.node_offset()), (plain.unwrap(), 6));
/// assert_eq!((downstream.node(), downstream.node_offset()), (world.unwrap(), 0));
/// ```
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq)]
#[cfg_attr(verus_keep_ghost, derive(vstd::prelude::Structural))]
pub enum Affinity {
    Upstream,
    Downstream,
}

/// Address an edit by its offset from the start of a text-bearing block.
/// For example, a selection can cross a bold span while both endpoints are
/// measured from the start of the same paragraph.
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
/// use stratalith_document::builder::{document, paragraph, text};
/// use stratalith_document::{Affinity, TextBlockPosition};
///
/// let mut content = None;
/// let doc = document([paragraph([text("A😀B").capture(&mut content)])]).unwrap();
///
/// let position = TextBlockPosition { block: doc.blocks()[0], offset: 2, affinity: Affinity::Downstream };
/// let node_position = position.to_node_position(&doc).unwrap();
///
/// assert_eq!(node_position.node(), content.unwrap());
/// assert_eq!(node_position.node_offset(), 2);
/// ```
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq)]
#[cfg_attr(verus_keep_ghost, derive(vstd::prelude::Structural))]
pub struct TextBlockPosition {
    pub block: NodeId,
    pub offset: usize,
    pub affinity: Affinity,
}

/// Ordered block-coordinate changes.
///
/// Offsets use the units defined by [`TextBlockPosition`]. An insertion's `len` is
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
    /// Where the original block's prefix, insertion point and suffix ended up.
    InsertFragment {
        at: TextBlockPosition,
        prefix: NodeId,
        caret: TextBlockPosition,
        suffix: TextBlockPosition,
    },
    RemoveBlock {
        block: NodeId,
        into: Option<TextBlockPosition>,
    },
}

#[cfg(verus_keep_ghost)]
verus! {
pub(crate) open spec fn step(p: TextBlockPosition, c: Change) -> (NodeId, int) {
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
        Change::RemoveBlock { block, into } if p.block == block => (into.unwrap().block, into.unwrap().offset as int),
        Change::InsertFragment { at, prefix, caret, suffix } if p.block == at.block =>
            if x > at.offset { (suffix.block, suffix.offset + x - at.offset) }
            else if follows(at.offset) { (caret.block, caret.offset as int) }
            else { (prefix, x) },
        _ => (p.block, x),
    }
}

pub(crate) open spec fn valid(p: TextBlockPosition, c: Change) -> bool {
    match c {
        Change::Insert { block, len, .. } => p.block != block || p.offset + len <= usize::MAX,
        Change::Delete { start, end, .. } => start <= end,
        Change::Join { right, offset, .. } => p.block != right || p.offset + offset <= usize::MAX,
        Change::RemoveBlock { block, into } => p.block != block || into.is_some(),
        Change::InsertFragment { at, suffix, .. } => p.block != at.block || suffix.offset + p.offset - at.offset <= usize::MAX,
        _ => true,
    }
}

pub(crate) open spec fn affinity(p: TextBlockPosition, c: Change) -> Affinity {
    match c {
        Change::InsertFragment { at, caret, .. } if p.block == at.block && p.offset == at.offset && p.affinity == Affinity::Downstream => caret.affinity,
        _ => p.affinity,
    }
}

pub(crate) open spec fn prefix(cs: Seq<Change>, initial: TextBlockPosition, n: int) -> TextBlockPosition
    decreases n
{
    if n <= 0 { initial } else {
        let next = step(prefix(cs, initial, n - 1), cs[n - 1]);
        TextBlockPosition { block: next.0, offset: next.1 as usize, affinity: affinity(prefix(cs, initial, n - 1), cs[n - 1]) }
    }
}

pub(crate) open spec fn admissible(cs: Seq<Change>, initial: TextBlockPosition) -> bool {
    forall|i: int| 0 <= i < cs.len() ==> #[trigger] valid(prefix(cs, initial, i), cs[i])
}

pub(crate) open spec fn stranded(p: TextBlockPosition, c: Change) -> bool {
    match c {
        Change::RemoveBlock { block, into } => p.block == block && into.is_none(),
        _ => false,
    }
}

pub(crate) open spec fn valid_through(cs: Seq<Change>, p: TextBlockPosition, n: int) -> bool {
    forall|i: int| 0 <= i < n ==> #[trigger] valid(prefix(cs, p, i), cs[i])
}

// Arithmetic must be valid up to the first removal without a destination.
// Later records are never inspected by the failed mapping.
pub(crate) open spec fn mappable(cs: Seq<Change>, p: TextBlockPosition) -> bool {
    forall|i: int| 0 <= i < cs.len() && valid_through(cs, p, i) ==>
        #[trigger] valid(prefix(cs, p, i), cs[i]) || stranded(prefix(cs, p, i), cs[i])
}

pub(crate) open spec fn failed_at(cs: Seq<Change>, p: TextBlockPosition, id: NodeId, i: int) -> bool {
    &&& 0 <= i < cs.len()
    &&& valid_through(cs, p, i)
    &&& stranded(prefix(cs, p, i), cs[i])
    &&& id == prefix(cs, p, i).block
}

pub(crate) open spec fn outcome(
    cs: Seq<Change>, p: TextBlockPosition, r: Result<TextBlockPosition, NodeId>,
) -> bool {
    match r {
        Ok(end) => admissible(cs, p) && end == prefix(cs, p, cs.len() as int),
        Err(id) => !admissible(cs, p) && exists|i: int| #[trigger] failed_at(cs, p, id, i),
    }
}

}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires valid(initial, *change) || stranded(initial, *change),
    ensures
        r.is_ok() == valid(initial, *change),
        r.is_ok() ==> (r.unwrap().block, r.unwrap().offset as int) == step(initial, *change)
            && r.unwrap().affinity == affinity(initial, *change),
        r.is_err() ==> stranded(initial, *change) && r.unwrap_err() == initial.block,
))]
fn apply_one(initial: TextBlockPosition, change: &Change) -> Result<TextBlockPosition, NodeId> {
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
            let Some(into) = into else { return Err(block) };
            pos.block = into.block;
            pos.offset = into.offset;
        }
        Change::InsertFragment { at, prefix, caret, suffix } if pos.block == at.block => {
            if pos.offset > at.offset {
                pos.block = suffix.block;
                pos.offset = suffix.offset + (pos.offset - at.offset);
            } else if pos.offset == at.offset && downstream {
                pos = caret;
            } else {
                pos.block = prefix;
            }
        }
        _ => {}
    }
    Ok(pos)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires mappable(changes@, initial),
    ensures outcome(changes@, initial, r),
        r.is_ok() == admissible(changes@, initial),
        r.is_ok() ==> r.unwrap() == prefix(changes@, initial, changes@.len() as int),
))]
pub(crate) fn apply(changes: &[Change], initial: TextBlockPosition) -> Result<TextBlockPosition, NodeId> {
    let mut pos = initial;
    let mut i = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= changes.len(),
            mappable(changes@, initial),
            valid_through(changes@, initial, i as int),
            pos == prefix(changes@, initial, i as int),
        decreases changes.len() - i,
    ))]
    while i < changes.len() {
        #[cfg(verus_keep_ghost)]
        proof! { assert(valid(pos, changes@[i as int]) || stranded(pos, changes@[i as int])); }
        pos = match apply_one(pos, &changes[i]) {
            Ok(next) => next,
            Err(id) => {
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(failed_at(changes@, initial, id, i as int));
                    assert(!valid(pos, changes@[i as int]));
                }
                return Err(id);
            }
        };
        i += 1;
    }
    Ok(pos)
}

#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        suffix <= removed, suffix <= inserted,
        location.offset + prefix + removed <= usize::MAX,
        location.offset + prefix + inserted <= usize::MAX,
    ensures
        final(cursor_position_changes)@ == replacement_records(
            old(cursor_position_changes)@, location, prefix, removed, inserted, suffix,
        ),
))]
pub(crate) fn record_replacement(
    location: TextBlockPosition,
    prefix: usize,
    removed: usize,
    inserted: usize,
    suffix: usize,
    cursor_position_changes: &mut Vec<Change>,
) {
    let start = location.offset + prefix;
    if removed > suffix {
        cursor_position_changes.push(Change::Delete {
            block: location.block,
            start,
            end: start + removed - suffix,
        });
    }
    if inserted > suffix {
        cursor_position_changes.push(Change::Insert {
            block: location.block,
            offset: start,
            len: inserted - suffix,
        });
    }
}

#[cfg(verus_keep_ghost)]
use vstd::std_specs::iter::IteratorSpec;

#[cfg(verus_keep_ghost)]
verus! {
pub(crate) open spec fn replacement_records(
    prior: Seq<Change>, location: TextBlockPosition, prefix: usize,
    removed: usize, inserted: usize, suffix: usize,
) -> Seq<Change> {
    let start = (location.offset + prefix) as usize;
    let deleted = if removed > suffix {
        prior.push(Change::Delete {
            block: location.block, start, end: (start + removed - suffix) as usize,
        })
    } else { prior };
    if inserted > suffix {
        deleted.push(Change::Insert {
            block: location.block, offset: start, len: (inserted - suffix) as usize,
        })
    } else { deleted }
}

pub(crate) open spec fn common_ends(a: Seq<char>, b: Seq<char>, p: int, s: int) -> bool {
    &&& 0 <= p && 0 <= s
    &&& p + s <= a.len() && p + s <= b.len()
    &&& a.take(p) == b.take(p)
    &&& a.skip(a.len() - s) == b.skip(b.len() - s)
    &&& p == a.len() || p == b.len() || a[p] != b[p]
    &&& p + s == a.len() || p + s == b.len() || a[a.len() - s - 1] != b[b.len() - s - 1]
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires m == a@.len(), n == b@.len(),
    ensures common_ends(a@, b@, r.0 as int, r.1 as int),
))]
fn matching_ends(a: &str, b: &str, m: usize, n: usize) -> (usize, usize) {
    let mut left = a.chars();
    let mut right = b.chars();
    let mut p = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            m == a@.len(), n == b@.len(), p <= m, p <= n,
            a@.take(p as int) == b@.take(p as int),
        invariant_except_break
            left.remaining() == a@.skip(p as int),
            right.remaining() == b@.skip(p as int),
        ensures p == m || p == n || a@[p as int] != b@[p as int],
        decreases m - p,
    ))]
    while p < m && p < n {
        if left.next() != right.next() {
            break;
        }
        #[cfg(verus_keep_ghost)]
        proof! { assert(a@.take(p + 1) =~= b@.take(p + 1)); }
        p += 1;
    }
    let mut left = a.chars();
    let mut right = b.chars();
    let mut s = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            m == a@.len(), n == b@.len(), p + s <= m, p + s <= n,
            a@.skip(m - s) == b@.skip(n - s),
        invariant_except_break
            left.remaining() == a@.take(m - s),
            right.remaining() == b@.take(n - s),
        ensures p + s == m || p + s == n || a@[m-s-1] != b@[n-s-1],
        decreases m - s,
    ))]
    while s < m - p && s < n - p {
        if left.next_back() != right.next_back() {
            break;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(a@[m-s-1] == b@[n-s-1]);
            assert forall|i: int| 0 <= i <= s implies #[trigger] a@.skip(m-s-1)[i] == b@.skip(n-s-1)[i] by {
                if i > 0 { assert(a@.skip(m-s)[i-1] == b@.skip(n-s)[i-1]); }
            }
            assert(a@.skip(m-s-1) =~= b@.skip(n-s-1));
        }
        s += 1;
    }
    (p, s)
}

#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        location.offset != 0 ==> location.offset + before@.len() <= usize::MAX,
        location.offset != 0 ==> location.offset + after@.len() <= usize::MAX,
    ensures
        before@.len() <= usize::MAX, after@.len() <= usize::MAX,
        exists|p: usize, s: usize|
            #[trigger] common_ends(before@, after@, p as int, s as int)
            && final(changes)@ == replacement_records(
                old(changes)@, location, p,
                (before@.len() - p) as usize, (after@.len() - p) as usize, s,
            ),
))]
pub(crate) fn record_position_changes_for_text_replacement(
    location: TextBlockPosition,
    before: &str,
    after: &str,
    changes: &mut Vec<Change>,
) {
    let m = before.chars().count();
    let n = after.chars().count();
    let (p, s) = matching_ends(before, after, m, n);
    record_replacement(location, p, m - p, n - p, s, changes);
}

#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        location.is_some() ==> location.unwrap().offset + old(target)@.len() <= usize::MAX,
        location.is_some() ==> location.unwrap().offset + text@.len() <= usize::MAX,
    ensures
        final(target)@ == text@,
        match location {
            None => final(changes)@ == old(changes)@,
            Some(at) => exists|p: usize, s: usize|
                #[trigger] common_ends(old(target)@, final(target)@, p as int, s as int)
                && final(changes)@ == replacement_records(
                    old(changes)@, at, p, (old(target)@.len() - p) as usize,
                    (final(target)@.len() - p) as usize, s,
                ),
        },
))]
pub(crate) fn replace_text(
    location: Option<TextBlockPosition>,
    target: &mut String,
    text: String,
    changes: &mut Vec<Change>,
) {
    if let Some(at) = location {
        record_position_changes_for_text_replacement(at, target, &text, changes);
    }
    *target = text;
}
