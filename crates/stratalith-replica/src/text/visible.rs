// Each entry stores the cumulative visible length through that run.
// Hidden runs repeat the preceding end, so an exact match must be skipped.
use super::element::{ElementId, ElementSpan};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {
pub(super) open spec fn sorted<K>(order: Seq<(K, usize)>) -> bool {
    forall|i: int, j: int| 0 <= i <= j < order.len() ==>
        #[trigger] order[i].1 <= #[trigger] order[j].1
}

pub(super) open spec fn length<K>(order: Seq<(K, usize)>) -> usize {
    if order.len() == 0 { 0 } else { order.last().1 }
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == length(order@)))]
pub(super) fn total<K>(order: &[(K, usize)]) -> usize {
    match order.last() {
        Some(entry) => entry.1,
        None => 0,
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(
    requires sorted(old(order)@),
        visible ==> length(old(order)@) + len <= usize::MAX,
    ensures sorted(final(order)@),
        final(order)@ == old(order)@.push((key,
            (length(old(order)@) + if visible { len as int } else { 0int }) as usize)),
        length(final(order)@) == length(old(order)@) + if visible { len as int } else { 0int },
))]
pub(super) fn append<K>(order: &mut Vec<(K, usize)>, key: K, len: usize, visible: bool) {
    let mut end = total(order);
    if visible {
        end += len;
    }
    order.push((key, end));
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|i: int, j: int| 0 <= i <= j < order.len() implies
            #[trigger] order@[i].1 <= #[trigger] order@[j].1 by {
            if i < old(order)@.len() {
                assert(old(order)@[i].1 <= old(order)@.last().1);
                if j < old(order)@.len() {
                    assert(old(order)@[i].1 <= old(order)@[j].1);
                }
            }
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires sorted(order@),
    ensures r.is_some() == (offset < length(order@)),
        r.is_some() ==> ({
            let (i, start) = r.unwrap();
            &&& i < order.len()
            &&& start == (if i == 0 { 0 } else { order@[i-1].1 })
            &&& start <= offset < order@[i as int].1
            &&& forall|j: int| 0 <= j < order.len() ==>
                (j < i) == (#[trigger] order@[j].1 <= offset)
        }),
))]
pub(super) fn locate<K>(order: &[(K, usize)], offset: usize) -> Option<(usize, usize)> {
    let mut lo = 0;
    let mut hi = order.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            sorted(order@), lo <= hi <= order.len(),
            forall|j: int| 0 <= j < lo ==> #[trigger] order@[j].1 <= offset,
            forall|j: int| hi <= j < order.len() ==> #[trigger] order@[j].1 > offset,
        decreases hi - lo,
    ))]
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        if order[mid].1 <= offset {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    if lo == order.len() {
        return None;
    }
    let start = if lo == 0 { 0 } else { order[lo - 1].1 };
    Some((lo, start))
}

// Convert a nonempty overlap into inclusive run-local scalar offsets.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires left < right, start < end, left < end, start < right,
    ensures r.0 <= r.1 < end - start,
        start + r.0 == (if left > start { left } else { start }),
        start + r.1 + 1 == (if right < end { right } else { end }),
))]
pub(super) fn overlap(left: usize, right: usize, start: usize, end: usize) -> (usize, usize) {
    let first = left.saturating_sub(start);
    let limit = end.min(right) - start;
    (first, limit - 1)
}

#[cfg_attr(verus_keep_ghost, verus_spec(
    requires super::element::valid(old(spans)@), start <= end, range.start <= range.end,
        first.character + (end - start) <= u32::MAX as int + 1,
    ensures super::element::valid(final(spans)@),
        ({
            let lo = if range.start > start { range.start } else { start };
            let hi = if range.end < end { range.end } else { end };
            let prior = super::element::expand(old(spans)@);
            let result = super::element::expand(final(spans)@);
            if lo < hi {
                result == prior + Seq::new((hi - lo) as nat, |i: int| ElementId {
                    insertion: first.insertion, character: (first.character + (lo - start) + i) as u32,
                })
            } else { result == prior }
        }),
))]
pub(super) fn push_overlap(
    spans: &mut Vec<ElementSpan>,
    first: ElementId,
    start: usize,
    end: usize,
    range: &std::ops::Range<usize>,
) {
    if range.start >= end || start >= range.end || start == end || range.start == range.end {
        return;
    }
    let (from, to) = overlap(range.start, range.end, start, end);
    let left = super::element::at(first, from);
    let right = super::element::at(first, to);
    ElementSpan::push(spans, left, right.character);
}

#[cfg(test)]
mod tests {
    use super::{ElementId, ElementSpan, append, locate, overlap, push_overlap, total};
    use crate::text::OperationId;

    #[test]
    fn deletion_merges_only_adjacent_ids_from_the_same_insertion() {
        let id = |sequence, character| ElementId {
            insertion: OperationId { writer: [1; 16], sequence, operation: 0 },
            character,
        };
        let mut spans = Vec::new();
        let range = 1..9;
        push_overlap(&mut spans, id(1, 0), 0, 3, &range);
        push_overlap(&mut spans, id(1, 3), 3, 5, &range);
        push_overlap(&mut spans, id(1, 5), 5, 5, &range);
        push_overlap(&mut spans, id(1, 6), 5, 7, &range);
        push_overlap(&mut spans, id(2, 8), 7, 11, &range);
        assert_eq!(spans, [
            ElementSpan { first: id(1, 1), last: 4 },
            ElementSpan { first: id(1, 6), last: 7 },
            ElementSpan { first: id(2, 8), last: 9 },
        ]);
        push_overlap(&mut spans, id(2, 10), 7, 11, &(8..8));
        assert_eq!(spans.last().unwrap().last, 9);
        assert_eq!(spans.len(), 3);
    }

    #[test]
    fn repeated_ends_and_all_partial_ranges_match_flattened_scalars() {
        for lengths in [vec![], vec![0, 0], vec![0, 3, 0, 0, 2, 1, 0], vec![1, 2, 3]] {
            let mut order = Vec::new();
            let mut flat = Vec::new();
            for (key, len) in lengths.into_iter().enumerate() {
                flat.extend((0..len).map(|local| (key, local)));
                // Zero visible length represents a hidden, nonempty run.
                append(&mut order, key, len.max(1), len != 0);
                assert_eq!(total(&order), flat.len());
            }
            for left in 0..=flat.len() {
                let found = locate(&order, left);
                assert_eq!(found.map(|(i, start)| (i, left - start)), flat.get(left).copied());
                for right in left + 1..=flat.len() {
                    let (i, mut start) = found.unwrap();
                    let mut actual = Vec::new();
                    for &(key, end) in &order[i..] {
                        if start >= right {
                            break;
                        }
                        if start < end {
                            let (first, last) = overlap(left, right, start, end);
                            actual.extend((first..=last).map(|local| (key, local)));
                        }
                        start = end;
                    }
                    assert_eq!(actual, flat[left..right]);
                }
            }
            assert_eq!(locate(&order, usize::MAX), None);
        }
    }
}
