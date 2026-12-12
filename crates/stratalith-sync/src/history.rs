use crate::message::{decode_id, encode_id};
use crate::{Delta, DeltaId, TargetId};
pub(super) use stratalith_store::History;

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

#[derive(Debug, Eq, PartialEq)]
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

#[derive(Debug, Default, Eq, PartialEq)]
pub(super) struct Ranges(Vec<Span>);

impl Ranges {
    pub(super) fn of(history: &History) -> Self {
        let mut spans = Vec::<Span>::new();
        for &id in history.keys() {
            if let Some(span) = spans.last_mut()
                && span.first.writer == id.writer
                && span.last.checked_add(1) == Some(id.sequence)
            {
                span.last = id.sequence;
            } else {
                spans.push(Span {
                    first: id,
                    last: id.sequence,
                });
            }
        }
        Self(spans)
    }

    pub(super) fn contains(&self, id: DeltaId) -> bool {
        let index = self.0.partition_point(|span| span.end() < id);
        self.0.get(index).is_some_and(|span| span.first <= id)
    }

    /// Walk stored IDs rather than expanding ranges supplied by a peer.
    pub(super) fn missing_from<T>(&self, history: &std::collections::BTreeMap<DeltaId, T>) -> Self {
        let mut missing = Vec::new();
        'spans: for span in &self.0 {
            let mut first = span.first;
            for (id, _) in history.range(span.first..=span.end()) {
                if first.sequence < id.sequence {
                    missing.push(Span {
                        first,
                        last: id.sequence - 1,
                    });
                }
                if id.sequence == span.last {
                    continue 'spans;
                }
                first.sequence = id.sequence + 1;
            }
            missing.push(Span {
                first,
                last: span.last,
            });
        }
        Self(missing)
    }

    pub(super) fn payloads(&self, history: &History, target: TargetId) -> Option<Vec<Delta>> {
        let mut deltas = Vec::new();
        for span in &self.0 {
            let mut records = history.range(span.first..=span.end());
            for sequence in span.first.sequence..=span.last {
                let (&id, payload) = records.next()?;
                if id.sequence != sequence {
                    return None;
                }
                deltas.push(Delta {
                    target,
                    id,
                    payload: payload.clone(),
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
        Ok(Self(spans))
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
    fn a_request_skips_known_ids_at_both_ends_and_in_the_middle_of_a_range() {
        let announced = Ranges(vec![span(0, u64::MAX)]);
        let history: History = [0, 2, u64::MAX]
            .map(|sequence| (id(sequence), vec![]))
            .into();

        let request = announced.missing_from(&history);

        assert_eq!(request, Ranges(vec![span(1, 1), span(3, u64::MAX - 1)]));
    }

    #[test]
    fn wire_ranges_reject_reversed_overlapping_or_unordered_intervals() {
        for invalid in [
            Ranges(vec![span(2, 1)]),
            Ranges(vec![span(0, 2), span(2, 4)]),
            Ranges(vec![span(3, 4), span(0, 1)]),
        ] {
            let mut bytes = Vec::new();
            invalid.encode(&mut bytes);

            let decoded = Ranges::decode(&bytes);

            assert!(decoded.is_err());
        }
    }
}
