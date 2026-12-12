// Each entry stores the cumulative visible length through that run.
// Hidden runs repeat the preceding end, so an exact match must be skipped.
use super::element::{ElementId, ElementSpan, TextEdit};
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

#[cfg(verus_keep_ghost)]
verus! {
type Index = Seq<(ElementId, usize)>;

pub(super) open spec fn begin(order: Index, i: int) -> int {
    if i == 0 { 0 } else { order[i-1].1 as int }
}

pub(super) open spec fn indexed(order: Index) -> bool {
    sorted(order) && forall|i: int| 0 <= i < order.len() ==>
        (#[trigger] order[i]).0.character + (order[i].1 - begin(order, i)) <= u32::MAX as int + 1
}

pub(super) open spec fn represents(order: Index, pos: int, id: ElementId) -> bool {
    exists|i: int| 0 <= i < order.len() && begin(order, i) <= pos < (#[trigger] order[i]).1
        && id.insertion == order[i].0.insertion
        && id.character == order[i].0.character + (pos - begin(order, i))
}

pub(super) open spec fn slice(order: Index, left: int, right: int, ids: Seq<ElementId>) -> bool {
    ids.len() == right - left && forall|j: int| 0 <= j < ids.len() ==>
        represents(order, left + j, #[trigger] ids[j])
}

proof fn extend_slice(order: Index, i: int, left: int, right: int, prior: Seq<ElementId>, result: Seq<ElementId>)
    requires indexed(order), 0 <= i < order.len(), left < right, begin(order, i) < right,
        left < order[i].1,
        slice(order, left, if begin(order, i) > left { begin(order, i) } else { left }, prior),
        ({
            let lo = if left > begin(order, i) { left } else { begin(order, i) };
            let hi = if right < order[i].1 { right } else { order[i].1 as int };
            let first = order[i].0;
            if lo < hi {
                result == prior + Seq::new((hi - lo) as nat, |j: int| ElementId {
                    insertion: first.insertion, character: (first.character + (lo - begin(order, i)) + j) as u32,
                })
            } else { result == prior }
        }),
    ensures slice(order, left, if right < order[i].1 { right } else { order[i].1 as int }, result),
{
    let start = begin(order, i);
    let lo = if left > start { left } else { start };
    let hi = if right < order[i].1 { right } else { order[i].1 as int };
    let first = order[i].0;
    assert(start <= order[i].1);
    assert forall|j: int| 0 <= j < result.len() implies represents(order, left + j, #[trigger] result[j]) by {
        if j < prior.len() {
            assert(result[j] == prior[j]);
        } else {
            assert(lo < hi);
            assert(start <= left + j < order[i].1);
            assert(result[j].insertion == first.insertion);
            assert(result[j].character == first.character + (left + j - start));
        }
    }
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires indexed(order@),
    ensures r.is_some() == (range.start <= range.end <= length(order@)),
        r.is_some() ==> super::element::valid(r.unwrap()@)
            && slice(order@, range.start as int, range.end as int, super::element::expand(r.unwrap()@)),
))]
pub(super) fn head_spans(
    order: &[(ElementId, usize)],
    range: std::ops::Range<usize>,
) -> Option<Vec<ElementSpan>> {
    if range.start > range.end || range.end > total(order) {
        return None;
    }
    let mut spans = Vec::new();
    if range.start == range.end {
        return Some(spans);
    }
    let (mut i, mut start) = locate(order, range.start)?;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            indexed(order@), range.start < range.end <= length(order@),
            i <= order.len(), start == begin(order@, i as int),
            i < order.len() ==> range.start < order@[i as int].1,
            super::element::valid(spans@),
            slice(order@, range.start as int,
                if start <= range.start { range.start as int }
                else if start < range.end { start as int } else { range.end as int },
                super::element::expand(spans@)),
        decreases order.len() - i,
    ))]
    while start < range.end {
        let (first, end) = order[i];
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost prior = super::element::expand(spans@); }
        push_overlap(&mut spans, first, start, end, &range);
        #[cfg(verus_keep_ghost)]
        proof! {
            extend_slice(order@, i as int, range.start as int, range.end as int,
                prior, super::element::expand(spans@));
        }
        start = end;
        i += 1;
    }
    Some(spans)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires indexed(order@),
    ensures r.is_some() == (offset < length(order@)),
        r.is_some() ==> represents(order@, offset as int, r.unwrap()),
))]
pub(super) fn visible_at(order: &[(ElementId, usize)], offset: usize) -> Option<ElementId> {
    let (i, start) = locate(order, offset)?;
    Some(super::element::at(order[i].0, offset - start))
}

// A hidden run contributes an empty range at its traversal position.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires indexed(order@), id.insertion == key.insertion, id.character >= key.character,
        exists|i: int| 0 <= i < order.len() && (#[trigger] order@[i]).0 == key,
        forall|i: int| 0 <= i < order.len() && (#[trigger] order@[i]).0 == key
            && order@[i].1 != begin(order@, i)
            ==> id.character - key.character < order@[i].1 - begin(order@, i),
    ensures exists|i: int| 0 <= i < order.len() && (#[trigger] order@[i]).0 == key && {
        let start = begin(order@, i);
        if order@[i].1 == start { r.start == start && r.end == start }
        else { r.start == start + id.character - key.character && r.end == r.start + 1 }
    },
))]
pub(super) fn range_of(
    order: &[(ElementId, usize)], key: ElementId, id: ElementId,
) -> std::ops::Range<usize> {
    let mut index = 0;
    let mut start = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            start == begin(order@, index as int),
            exists|i: int| index <= i < order.len() && (#[trigger] order@[i]).0 == key,
        decreases order.len() - index,
    ))]
    while order[index].0 != key {
        start = order[index].1;
        index += 1;
    }
    if order[index].1 == start {
        return start..start;
    }
    let offset = start + (id.character - key.character) as usize;
    offset..offset + 1
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires indexed(order@),
    ensures r.is_some() == (range.start <= range.end <= length(order@)),
        r.is_some() ==> match r.unwrap() {
            TextEdit::Replace { insert_after, deletes, text: inserted } => {
                &&& inserted == text
                &&& insert_after.is_some() == (range.start > 0)
                &&& insert_after.is_some() ==> represents(order@, range.start - 1, insert_after.unwrap())
                &&& super::element::valid(deletes@)
                &&& slice(order@, range.start as int, range.end as int, super::element::expand(deletes@))
            },
            _ => false,
        },
))]
pub(super) fn head_replace(
    order: &[(ElementId, usize)],
    range: std::ops::Range<usize>,
    text: String,
) -> Option<TextEdit> {
    let start = range.start;
    let deletes = head_spans(order, range)?;
    let insert_after = if start == 0 { None } else { visible_at(order, start - 1) };
    Some(TextEdit::Replace { insert_after, deletes, text })
}

#[cfg(verus_keep_ghost)]
use vstd::std_specs::iter::IteratorSpec;

#[cfg(verus_keep_ghost)]
verus! {
pub(super) open spec fn rendered(parts: Seq<(bool, &str)>, n: int) -> Seq<char>
    decreases n,
{
    if n <= 0 { seq![] } else {
        let prior = rendered(parts, n-1);
        if parts[n-1].0 { prior + parts[n-1].1@ } else { prior }
    }
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires parts.obeys_prophetic_iter_laws(), parts.remaining().len() == _count,
    ensures r@ == rendered(parts.remaining(), parts.remaining().len() as int),
        parts.produces().len() == _count,
        forall|i: int| 0 <= i < _count ==> #[trigger] parts.produces()[i],
))]
pub(super) fn render<'a, I: Iterator<Item = (bool, &'a str)>>(parts: I, _count: usize) -> String {
    let mut iter = parts;
    let mut text = String::new();
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost all = parts.remaining();
        let ghost mut n = 0int;
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            all == parts.remaining(), iter.obeys_prophetic_iter_laws(), 0 <= n <= all.len(), all.len() == _count,
            iter.remaining() == all.skip(n), text@ == rendered(all, n),
            n == 0 ==> iter.produces() == parts.produces(),
            n > 0 ==> parts.produces().len() == _count && iter.produces() == parts.produces().skip(n),
            forall|i: int| 0 <= i < n ==> #[trigger] parts.produces()[i],
        decreases _count - n,
    ))]
    loop {
        let Some((shown, body)) = iter.next() else {
            #[cfg(verus_keep_ghost)]
            proof! { assert(n == _count); }
            return text;
        };
        if shown {
            text.push_str(body);
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert((shown, body) == all[n]);
            assert(iter.remaining() =~= all.skip(n+1));
            assert(parts.produces()[n]);
            assert(iter.produces() =~= parts.produces().skip(n+1));
            n = n+1;
        }
    }
}

#[cfg(test)]
mod tests {
    #[test]
    fn rendered_scalars_match_visible_index() {
        let parts = [(false, "😀"), (true, "á"), (false, "xy"), (true, "文🌱")];
        for n in 0..=parts.len() {
            let mut order = Vec::new();
            for (i, &(shown, body)) in parts[..n].iter().enumerate() {
                append(&mut order, i, body.chars().count(), shown);
            }
            let text = super::render(parts[..n].iter().copied(), n);
            assert_eq!(text, ["", "", "á", "á", "á文🌱"][n]);
            assert_eq!(total(&order), text.chars().count());
        }
    }

    use super::{ElementId, ElementSpan, TextEdit, append, head_replace, locate, push_overlap, total};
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
                let first = ElementId {
                    insertion: OperationId { writer: [0; 16], sequence: key as u64, operation: 0 },
                    character: 10,
                };
                append(&mut order, first, len.max(1), len != 0);
                assert_eq!(total(&order), flat.len());
            }
            for left in 0..=flat.len() {
                let found = locate(&order, left);
                assert_eq!(found.map(|(i, start)| (i, left - start)), flat.get(left).copied());
                for right in 0..=flat.len() + 1 {
                    let edit = head_replace(&order, left..right, "猫😀".into());
                    if right < left || right > flat.len() {
                        assert!(edit.is_none());
                        continue;
                    }
                    let Some(TextEdit::Replace { insert_after, deletes, text }) = edit else {
                        panic!("expected a replacement");
                    };
                    assert_eq!(text, "猫😀");
                    assert_eq!(
                        insert_after.map(|id| (id.insertion.sequence as usize, (id.character - 10) as usize)),
                        left.checked_sub(1).map(|i| flat[i]),
                    );
                    let mut actual = Vec::new();
                    for span in deletes {
                        let key = span.first.insertion.sequence as usize;
                        for character in span.first.character..=span.last {
                            actual.push((key, (character - 10) as usize));
                        }
                    }
                    assert_eq!(actual, flat[left..right]);
                }
            }
            assert_eq!(locate(&order, usize::MAX), None);
        }
    }
}
