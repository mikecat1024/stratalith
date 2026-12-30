//! Opt-in transport framing. A batch covers one consecutive interval from one
//! writer and target. Individual deltas retain their usual receipt semantics.
use crate::message::{decode_id, encode_id};
use crate::{Delta, Message};
use deltalith_store::page;
use std::collections::VecDeque;

const REQUEST: &[u8] = b"STBR\x01";
const DATA: &[u8] = b"STBD\x01";
pub(super) const LIMIT: usize = 1024 * 1024;

pub enum Frame {
    Single(Message),
    Replay(crate::SyncState),
    Deltas(Vec<Delta>),
}

/// Request a batched replay. Other message types keep their existing framing.
///
/// ```
/// use deltalith_protocol::{Apply,Session,TargetId,batch};
/// let client=Session::new(TargetId([1;16]),[2;16],(),|_,_|Ok::<_,()>(Apply::Applied));
///
/// let bytes=batch::request(&client.subscribe());
///
/// assert!(matches!(batch::decode(&bytes)?, batch::Frame::Replay(_)));
/// # Ok::<(), &'static str>(())
/// ```
pub fn request(message: &Message) -> Vec<u8> {
    let mut bytes = Vec::new();
    if matches!(message, Message::Subscribe(_)) {
        bytes.extend(REQUEST);
    }
    bytes.extend(message.to_bytes());
    bytes
}

/// Drain one frame. Gaps, writer changes and large records end the current page.
///
/// ```
/// use deltalith_protocol::{batch,Delta,DeltaId,TargetId};
/// let mut queue=(0..256).map(|sequence|Delta{target:TargetId([1;16]),id:DeltaId{writer:[2;16],sequence},payload:vec![42]}).collect();
///
/// let bytes=batch::next(&mut queue).unwrap();
///
/// assert!(matches!(batch::decode(&bytes)?, batch::Frame::Deltas(rows) if rows.len() == 256));
/// # Ok::<(), &'static str>(())
/// ```
pub fn next(queue: &mut VecDeque<Delta>) -> Option<Vec<u8>> {
    let first = queue.pop_front()?;
    let mut size = first.payload.len();
    let mut rows = vec![first.payload];
    while rows.len() < 256
        && let Some(delta) = queue.front()
    {
        if delta.target != first.target
            || delta.id.writer != first.id.writer
            || first.id.sequence.checked_add(rows.len() as u64) != Some(delta.id.sequence)
            || size.saturating_add(delta.payload.len()) > LIMIT
        {
            break;
        }
        size += delta.payload.len();
        rows.push(queue.pop_front().unwrap().payload);
    }
    if rows.len() == 1 {
        return Some(
            Message::Delta(Delta {
                payload: rows.pop().unwrap(),
                ..first
            })
            .to_bytes(),
        );
    }
    let mut bytes = DATA.to_vec();
    bytes.extend(first.target.0);
    encode_id(first.id, &mut bytes);
    bytes.extend(page::encode(&rows).expect("bounded batch"));
    Some(bytes)
}

/// Reject an entire malformed interval before dispatching any of its rows.
///
/// ```
/// use deltalith_protocol::batch;
/// let truncated=b"STBD\x01";
///
/// let result=batch::decode(truncated);
///
/// assert!(result.is_err());
/// ```
pub fn decode(bytes: &[u8]) -> Result<Frame, &'static str> {
    let invalid = "invalid batch";
    if let Some(data) = bytes.strip_prefix(DATA) {
        let (target, mut input) = data.split_first_chunk().ok_or(invalid)?;
        let start = decode_id(&mut input)?;
        let rows = page::decode(input, LIMIT).ok_or(invalid)?;
        let mut deltas = Vec::with_capacity(rows.len());
        for (offset, payload) in rows.into_iter().enumerate() {
            let sequence = start.sequence.checked_add(offset as u64).ok_or(invalid)?;
            deltas.push(Delta {
                target: crate::TargetId(*target),
                id: crate::DeltaId { sequence, ..start },
                payload,
            });
        }
        return Ok(Frame::Deltas(deltas));
    }
    let request = bytes.strip_prefix(REQUEST);
    let message = Message::from_bytes(request.unwrap_or(bytes))?;
    match (request, message) {
        (Some(_), Message::Subscribe(state)) => Ok(Frame::Replay(state)),
        (Some(_), _) => Err(invalid),
        (None, message) => Ok(Frame::Single(message)),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{DeltaId, TargetId};

    #[test]
    fn pages_preserve_gaps_writer_changes_and_exact_bytes() {
        let mut queue: VecDeque<_> = (0..600)
            .filter(|n| *n != 310)
            .map(|sequence| Delta {
                target: TargetId([0; 16]),
                id: DeltaId {
                    writer: [u8::from(sequence > 400); 16],
                    sequence,
                },
                payload: sequence.to_le_bytes().to_vec(),
            })
            .collect();
        let expected: Vec<_> = queue.iter().cloned().map(Message::Delta).collect();
        let mut actual = Vec::new();
        let mut sizes = Vec::new();

        while let Some(bytes) = next(&mut queue) {
            let frame = decode(&bytes).unwrap();
            let Frame::Deltas(deltas) = frame else {
                panic!("expected a batch")
            };
            sizes.push(deltas.len());
            actual.extend(deltas.into_iter().map(Message::Delta));
        }

        assert_eq!(sizes, [256, 54, 90, 199]);
        assert_eq!(actual, expected);
    }
}
