//! Map a writer's consecutive IDs to consecutive rows without one entry per edit.
//! A gap in either sequence starts another span. IDs may arrive out of order.

use super::DeltaId;
use std::collections::BTreeMap;

#[derive(Clone, Copy)]
pub struct RowSpan {
    pub first: DeltaId,
    pub row: usize,
    pub len: usize,
}

impl RowSpan {
    fn offset(&self, id: DeltaId) -> Option<usize> {
        if self.first.writer != id.writer {
            return None;
        }
        let offset = usize::try_from(id.sequence.checked_sub(self.first.sequence)?).ok()?;
        (offset < self.len).then_some(offset)
    }
}

#[derive(Default)]
pub struct RowIndex(BTreeMap<DeltaId, RowSpan>);

impl RowIndex {
    /// Return false without changing the index on an overlap or overflow.
    ///
    /// ```
    /// use deltalith_store::{DeltaId, index::{RowIndex, RowSpan}};
    /// let mut index = RowIndex::default();
    /// let span = RowSpan { first: DeltaId { writer: [1;16], sequence: 42 }, row: 1, len: 8 };
    ///
    /// let added = index.insert(span);
    ///
    /// assert!(added);
    /// assert!(!index.insert(span));
    /// ```
    pub fn insert(&mut self, span: RowSpan) -> bool {
        let RowSpan { first, row, len } = span;
        if len == 0
            || row.checked_add(len - 1).is_none()
            || first.sequence.checked_add((len - 1) as u64).is_none()
        {
            return false;
        }
        if let Some((next, _)) = self.0.range(first..).next()
            && span.offset(*next).is_some()
        {
            return false;
        }
        if let Some((_, prev)) = self.0.range_mut(..first).next_back()
            && prev.first.writer == first.writer
        {
            let distance = first.sequence - prev.first.sequence;
            if distance < prev.len as u64 {
                return false;
            }
            if distance == prev.len as u64
                && prev.row.checked_add(prev.len) == Some(row)
                && let Some(total) = prev.len.checked_add(len)
            {
                prev.len = total;
                return true;
            }
        }
        self.0.insert(first, span);
        true
    }

    /// Look up an ID without expanding the surrounding span.
    ///
    /// ```
    /// use deltalith_store::{DeltaId, index::{RowIndex, RowSpan}};
    /// let first = DeltaId { writer: [1;16], sequence: 42 };
    /// let mut index = RowIndex::default();
    /// index.insert(RowSpan { first, row: 1, len: 8 });
    ///
    /// let row = index.get(DeltaId { sequence: 45, ..first });
    ///
    /// assert_eq!(row, Some(4));
    /// ```
    pub fn get(&self, id: DeltaId) -> Option<usize> {
        let span = self.0.range(..=id).next_back()?.1;
        Some(span.row + span.offset(id)?)
    }

    /// Spans are ordered by writer and sequence, including across gaps.
    ///
    /// ```
    /// use deltalith_store::{DeltaId, index::{RowIndex, RowSpan}};
    /// let mut index = RowIndex::default();
    /// for row in 0..1000 {
    ///     index.insert(RowSpan { first: DeltaId { writer: [1;16], sequence: row as u64 }, row, len: 1 });
    /// }
    ///
    /// let count = index.spans().count();
    ///
    /// assert_eq!(count, 1);
    /// ```
    pub fn spans(&self) -> impl Iterator<Item = RowSpan> + '_ {
        self.0.values().copied()
    }

    /// Return the largest known sequence for one writer, even with gaps.
    ///
    /// ```
    /// use deltalith_store::{DeltaId, index::{RowIndex, RowSpan}};
    /// let mut index = RowIndex::default();
    /// let first = DeltaId { writer: [1;16], sequence: 42 };
    /// index.insert(RowSpan { first, row: 1, len: 8 });
    ///
    /// let last = index.last(first.writer);
    ///
    /// assert_eq!(last, Some(49));
    /// ```
    pub fn last(&self, writer: [u8; 16]) -> Option<u64> {
        let end = DeltaId {
            writer,
            sequence: u64::MAX,
        };
        let span = self.0.range(..=end).next_back()?.1;
        (span.first.writer == writer).then(|| span.first.sequence + (span.len - 1) as u64)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn out_of_order_spans_keep_holes_and_reject_overlaps() {
        let mut index = RowIndex::default();
        let span = |sequence, row, len| RowSpan {
            first: DeltaId {
                writer: [0; 16],
                sequence,
            },
            row,
            len,
        };
        assert!(index.insert(span(9, 0, 4)));
        assert!(index.insert(span(3, 4, 3)));
        assert!(index.insert(span(u64::MAX, 7, 1)));

        let overlaps_end = index.insert(span(4, 8, 3));
        let overlaps_start = index.insert(span(6, 8, 4));
        let overflow = index.insert(span(u64::MAX - 1, 8, 3));

        assert!(!overlaps_end && !overlaps_start && !overflow);
        assert_eq!(index.get(span(6, 0, 1).first), None);
        assert_eq!(index.get(span(5, 0, 1).first), Some(6));
        assert_eq!(index.get(span(u64::MAX, 0, 1).first), Some(7));
        assert_eq!(index.last([1; 16]), None);
    }
}
