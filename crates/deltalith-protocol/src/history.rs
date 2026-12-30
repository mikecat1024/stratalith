use crate::message::{decode_id, encode_id};
use crate::{Delta, DeltaId, TargetId};
#[cfg(test)]
pub(super) use deltalith_store::History;
use std::collections::VecDeque;

/// Exact receipts for one target, including out-of-order deltas held for retry.
#[derive(Debug, Eq, PartialEq)]
pub struct SyncState {
    pub target: TargetId,
    pub(super) ranges: Ranges,
}

/// The part of a subscription's advertised history that the relay lacks.
#[derive(Debug, Eq, PartialEq)]
pub struct DeltaRequest {
    pub target: TargetId,
    pub(super) ranges: Ranges,
}

/// Live deltas waiting for the transport, in publication order. Keep one
/// queue per session and discard it on resubscribe. The new subscription
/// covers all retained IDs, including any that were never transmitted.
#[derive(Default)]
pub struct UploadQueue {
    pub(super) ranges: Ranges,
}

impl Extend<DeltaId> for UploadQueue {
    fn extend<T: IntoIterator<Item = DeltaId>>(&mut self, iter: T) {
        for id in iter {
            self.ranges.append(id, id.sequence);
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
struct Span {
    first: DeltaId,
    last: u64,
}

impl Span {
    fn end(&self) -> DeltaId {
        DeltaId {
            sequence: self.last,
            ..self.first
        }
    }
}

#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub(super) struct Ranges(VecDeque<Span>);

impl Ranges {
    pub(super) fn of<T>(
        history: &std::collections::BTreeMap<DeltaId, T>,
        index: &deltalith_store::index::RowIndex,
    ) -> Self {
        let mut spans = Self::default();
        let mut raw = history.keys().copied().peekable();
        for run in index.spans() {
            while let Some(id) = raw.next_if(|id| *id < run.first) {
                spans.append(id, id.sequence);
            }
            spans.append(run.first, run.first.sequence + (run.len - 1) as u64);
        }
        for id in raw {
            spans.append(id, id.sequence);
        }
        spans
    }

    fn append(&mut self, first: DeltaId, last: u64) {
        if let Some(span) = self.0.back_mut()
            && span.first.writer == first.writer
            && span.last.checked_add(1) == Some(first.sequence)
        {
            span.last = last;
        } else {
            self.0.push_back(Span { first, last });
        }
    }

    pub(super) fn take_page(
        &mut self,
        target: TargetId,
        load: impl Fn(DeltaId) -> Option<Vec<u8>>,
    ) -> Option<Vec<Delta>> {
        let Some(first) = self.0.front_mut() else {
            return Some(Vec::new());
        };
        let mut page = Vec::new();
        let mut bytes = 0usize;
        for sequence in
            first.first.sequence..=first.last.min(first.first.sequence.saturating_add(255))
        {
            let id = DeltaId {
                sequence,
                ..first.first
            };
            let payload = load(id)?;
            bytes = bytes.saturating_add(payload.len());
            if bytes > crate::batch::LIMIT && !page.is_empty() {
                break;
            }
            page.push(Delta {
                target,
                id,
                payload,
            });
        }
        // Advance only when the entire page is available for transmission.
        let last = page.last()?.id.sequence;
        if last == first.last {
            self.0.pop_front();
        } else {
            first.first.sequence = last + 1;
        }
        Some(page)
    }

    pub(super) fn contains(&self, id: DeltaId) -> bool {
        let index = self.0.partition_point(|span| span.end() < id);
        self.0.get(index).is_some_and(|span| span.first <= id)
    }

    pub(super) fn payloads(
        &self,
        target: TargetId,
        load: impl Fn(DeltaId) -> Option<Vec<u8>>,
    ) -> Option<Vec<Delta>> {
        let mut deltas = Vec::new();
        for span in &self.0 {
            for sequence in span.first.sequence..=span.last {
                let id = DeltaId {
                    sequence,
                    ..span.first
                };
                deltas.push(Delta {
                    target,
                    id,
                    payload: load(id)?,
                });
            }
        }
        Some(deltas)
    }

    pub(super) fn encode(&self, bytes: &mut Vec<u8>) {
        for span in &self.0 {
            encode_id(span.first, bytes);
            bytes.extend(span.last.to_le_bytes());
        }
    }

    pub(super) fn decode(mut bytes: &[u8]) -> Result<Self, &'static str> {
        let mut spans = Vec::<Span>::new();
        while !bytes.is_empty() {
            let first = decode_id(&mut bytes)?;
            let (last, tail) = bytes
                .split_first_chunk()
                .ok_or("truncated sequence range")?;
            let last = u64::from_le_bytes(*last);
            bytes = tail;
            if first.sequence > last
                || spans.last().is_some_and(|prev| {
                    prev.end() >= first
                        || (prev.first.writer == first.writer
                            && prev.last.checked_add(1) == Some(first.sequence))
                })
            {
                return Err("invalid sequence range");
            }
            spans.push(Span { first, last });
        }
        Ok(Self(spans.into()))
    }
}

// Intersect a sorted store scan with the advertised intervals. Only gaps
// that the relay will actually request need to survive a page boundary.
#[derive(Default)]
pub(super) struct Gaps {
    span: usize,
    next: Option<u64>,
    missing: Ranges,
}

impl Gaps {
    pub(super) fn observe(&mut self, known: &Ranges, id: DeltaId) {
        while let Some(span) = known.0.get(self.span) {
            let first = DeltaId {
                sequence: self.next.unwrap_or(span.first.sequence),
                ..span.first
            };
            if id < first {
                return;
            }
            if id > span.end() {
                self.missing.append(first, span.last);
            } else {
                if id > first {
                    self.missing.append(first, id.sequence - 1);
                }
                if id.sequence < span.last {
                    self.next = Some(id.sequence + 1);
                    return;
                }
            }
            self.span += 1;
            self.next = None;
        }
    }

    pub(super) fn finish(mut self, known: &Ranges) -> Ranges {
        for span in known.0.iter().skip(self.span) {
            let first = DeltaId {
                sequence: self.next.take().unwrap_or(span.first.sequence),
                ..span.first
            };
            self.missing.append(first, span.last);
        }
        self.missing
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn id(sequence: u64) -> DeltaId {
        DeltaId {
            writer: [1; 16],
            sequence,
        }
    }

    fn span(first: u64, last: u64) -> Span {
        Span {
            first: id(first),
            last,
        }
    }

    #[test]
    fn blocked_upload_coalesces_live_edits_without_reordering_writers() {
        let mut queue = UploadQueue::default();
        let other = DeltaId {
            writer: [0; 16],
            sequence: 4,
        };

        queue.extend((0..10_000).map(id));
        queue.extend([other, id(10_000)]);

        assert_eq!(
            queue.ranges.0,
            [
                span(0, 9999),
                Span {
                    first: other,
                    last: 4
                },
                span(10_000, 10_000)
            ]
        );
    }

    #[test]
    fn a_request_skips_known_ids_at_both_ends_and_in_the_middle_of_a_range() {
        let announced = Ranges(VecDeque::from([span(0, u64::MAX)]));
        let history: History = [0, 2, u64::MAX]
            .map(|sequence| (id(sequence), vec![]))
            .into();

        let mut gaps = Gaps::default();
        for &id in history.keys() {
            gaps.observe(&announced, id);
        }
        let request = gaps.finish(&announced);

        assert_eq!(
            request,
            Ranges(VecDeque::from([span(1, 1), span(3, u64::MAX - 1)]))
        );
    }

    #[test]
    fn retry_preserves_the_cursor_and_large_payloads_travel_alone() {
        let mut ranges = Ranges(VecDeque::from([span(0, 2), span(5, 5)]));
        let target = TargetId([0; 16]);

        let failed = ranges.take_page(target, |key| (key.sequence == 0).then(Vec::new));
        let first = ranges
            .take_page(target, |_| Some(vec![1; crate::batch::LIMIT + 1]))
            .unwrap();
        let second = ranges.take_page(target, |_| Some(vec![1])).unwrap();
        let tail = ranges.take_page(target, |_| Some(vec![2])).unwrap();

        assert!(failed.is_none());
        assert_eq!(first.iter().map(|d| d.id).collect::<Vec<_>>(), [id(0)]);
        assert_eq!(
            second.iter().map(|d| d.id).collect::<Vec<_>>(),
            [id(1), id(2)]
        );
        assert_eq!(tail[0].id, id(5));
        assert!(ranges.0.is_empty());
    }

    #[test]
    fn wire_ranges_reject_reversed_overlapping_or_unordered_intervals() {
        for invalid in [
            Ranges(VecDeque::from([span(2, 1)])),
            Ranges(VecDeque::from([span(0, 2), span(2, 4)])),
            Ranges(VecDeque::from([span(3, 4), span(0, 1)])),
        ] {
            let mut bytes = Vec::new();
            invalid.encode(&mut bytes);

            let decoded = Ranges::decode(&bytes);

            assert!(decoded.is_err());
        }
    }
}
