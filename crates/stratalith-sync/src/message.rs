/// Identifies a synchronized object across connections and replicas.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct TargetId(pub [u8; 16]);

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Delta {
    pub target: TargetId,
    pub payload: Vec<u8>,
}

#[derive(Debug, Eq, PartialEq)]
pub enum Message {
    Subscribe(TargetId),
    /// The relay has registered the subscription. Live delivery starts at registration.
    Subscribed(TargetId),
    Delta(Delta),
}

const VERSION: &[u8] = b"STSY\x01";

impl Message {
    /// One complete transport message carries one sync message. The delta uses
    /// all bytes after the tag and the fixed-width target ID.
    ///
    /// ```
    /// use stratalith_sync::{Message, TargetId};
    /// let subscribe = Message::Subscribe(TargetId([1; 16]));
    ///
    /// let bytes = subscribe.to_bytes();
    ///
    /// assert_eq!(Message::from_bytes(&bytes)?, subscribe);
    /// # Ok::<(), &'static str>(())
    /// ```
    pub fn to_bytes(&self) -> Vec<u8> {
        let (tag, target, payload): (u8, _, &[u8]) = match self {
            Self::Subscribe(target) => (0, target, &[]),
            Self::Subscribed(target) => (1, target, &[]),
            Self::Delta(delta) => (2, &delta.target, &delta.payload),
        };
        let mut bytes = Vec::with_capacity(VERSION.len() + 17 + payload.len());
        bytes.extend_from_slice(VERSION);
        bytes.push(tag);
        bytes.extend_from_slice(&target.0);
        bytes.extend_from_slice(payload);
        bytes
    }

    /// ```
    /// use stratalith_sync::{Delta, Message, TargetId};
    /// let delta = Message::Delta(Delta { target: TargetId([2; 16]), payload: vec![0, 255] });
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
        let (id, payload) = body.split_first_chunk().ok_or("truncated sync target")?;
        let target = TargetId(*id);
        match tag {
            0 if payload.is_empty() => Ok(Self::Subscribe(target)),
            1 if payload.is_empty() => Ok(Self::Subscribed(target)),
            2 => Ok(Self::Delta(Delta {
                target,
                payload: payload.to_vec(),
            })),
            _ => Err("invalid sync message"),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn subscription_frames_reject_truncation_unknown_tags_and_trailing_bytes() {
        let bytes = Message::Subscribe(TargetId([7; 16])).to_bytes();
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
