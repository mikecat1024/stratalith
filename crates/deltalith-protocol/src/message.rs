use crate::history::{DeltaRequest, Ranges, SyncState};
use crate::{Delta, DeltaId, TargetId};

pub(super) fn encode_id(id: DeltaId, bytes: &mut Vec<u8>) {
    bytes.extend(id.writer);
    bytes.extend(id.sequence.to_le_bytes());
}

pub(super) fn decode_id(bytes: &mut &[u8]) -> Result<DeltaId, &'static str> {
    let (writer, tail) = bytes.split_first_chunk().ok_or("truncated writer ID")?;
    let (sequence, tail) = tail.split_first_chunk().ok_or("truncated sequence")?;
    *bytes = tail;
    Ok(DeltaId {
        writer: *writer,
        sequence: u64::from_le_bytes(*sequence),
    })
}

#[derive(Debug, Eq, PartialEq)]
pub enum Message {
    Subscribe(SyncState),
    /// Follows the replay and requests the missing uploads from this subscription.
    Subscribed(DeltaRequest),
    Delta(Delta),
    /// The relay has durably committed these bytes, including an identical retry.
    Persisted {
        target: TargetId,
        id: DeltaId,
    },
}

const VERSION: &[u8] = b"STSY\x03";

impl Message {
    /// Each transport message carries one subscription, replay request, delta or confirmation.
    ///
    /// ```
    /// # mod app { include!(concat!(env!("CARGO_MANIFEST_DIR"), "/examples/support/register.rs")); }
    /// use deltalith_protocol::{Session, Message, TargetId};
    /// let session = Session::new(TargetId([1; 16]), [2; 16], app::Register::new(2), app::Register::apply);
    /// let subscribe = session.subscribe();
    ///
    /// let bytes = subscribe.to_bytes();
    ///
    /// assert_eq!(Message::from_bytes(&bytes)?, subscribe);
    /// # Ok::<(), &'static str>(())
    /// ```
    pub fn to_bytes(&self) -> Vec<u8> {
        let (tag, target) = match self {
            Self::Subscribe(state) => (0, state.target),
            Self::Subscribed(request) => (1, request.target),
            Self::Delta(delta) => (2, delta.target),
            Self::Persisted { target, .. } => (3, *target),
        };
        let mut bytes = VERSION.to_vec();
        bytes.push(tag);
        bytes.extend(target.0);
        match self {
            Self::Subscribe(state) => state.ranges.encode(&mut bytes),
            Self::Subscribed(request) => request.ranges.encode(&mut bytes),
            Self::Delta(delta) => {
                encode_id(delta.id, &mut bytes);
                bytes.extend_from_slice(&delta.payload);
            }
            Self::Persisted { id, .. } => encode_id(*id, &mut bytes),
        }
        bytes
    }

    /// ```
    /// use deltalith_protocol::{Delta, DeltaId, Message, TargetId};
    /// let id = DeltaId { writer: [1; 16], sequence: 0 };
    /// let delta = Message::Delta(Delta { target: TargetId([2; 16]), id, payload: vec![0, 255] });
    /// let bytes = delta.to_bytes();
    ///
    /// let decoded = Message::from_bytes(&bytes)?;
    ///
    /// assert_eq!(decoded, delta);
    /// # Ok::<(), &'static str>(())
    /// ```
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, &'static str> {
        let body = bytes.strip_prefix(VERSION).ok_or("unknown sync format")?;
        let (tag, body) = body.split_first().ok_or("missing sync message tag")?;
        let (id, mut payload) = body.split_first_chunk().ok_or("truncated sync target")?;
        let target = TargetId(*id);
        match tag {
            0 => Ok(Self::Subscribe(SyncState {
                target,
                ranges: Ranges::decode(payload)?,
            })),
            1 => Ok(Self::Subscribed(DeltaRequest {
                target,
                ranges: Ranges::decode(payload)?,
            })),
            2 => Ok(Self::Delta(Delta {
                target,
                id: decode_id(&mut payload)?,
                payload: payload.to_vec(),
            })),
            3 => {
                let id = decode_id(&mut payload)?;
                if !payload.is_empty() {
                    return Err("trailing bytes in persistence confirmation");
                }
                Ok(Self::Persisted { target, id })
            }
            _ => Err("invalid sync message"),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn subscription_frames_reject_truncation_unknown_tags_and_trailing_bytes() {
        let bytes = Message::Subscribe(SyncState {
            target: TargetId([7; 16]),
            ranges: Ranges::default(),
        })
        .to_bytes();
        let mut unknown = bytes.clone();
        unknown[VERSION.len()] = 255;
        let mut trailing = bytes.clone();
        trailing.push(0);

        let truncated = (0..bytes.len()).all(|n| Message::from_bytes(&bytes[..n]).is_err());
        let unknown_tag = Message::from_bytes(&unknown);
        let extra_byte = Message::from_bytes(&trailing);

        assert!(truncated);
        assert!(unknown_tag.is_err());
        assert!(extra_byte.is_err());
    }
}
