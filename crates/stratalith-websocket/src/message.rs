use alloc::{string::String, vec::Vec};
use core::{mem, str};

use crate::ProtocolError;
use crate::frame::{ControlOpcode, DataOpcode, FrameHeader, Opcode};

/// One message, Ping, or Pong. Receiving a Close frame completes the closing
/// handshake once any required reply is written to the output buffer. The endpoint
/// reports [`crate::ReceiveProgress::ClosingHandshakeComplete`] (RFC 6455 §§5.5.1, 7.1.2).
#[derive(Debug, PartialEq, Eq)]
pub enum Event {
    Message(Message),
    /// The matching Pong has already been appended to output (§5.5.2).
    Ping(Vec<u8>),
    Pong(Vec<u8>),
}

/// Application data of one complete WebSocket message (RFC 6455 §§5.6, 6).
#[derive(Debug, PartialEq, Eq)]
pub enum Message {
    Text(String),
    Binary(Vec<u8>),
}

impl Message {
    pub(super) fn opcode(&self) -> Opcode {
        Opcode::Data(match self {
            Self::Text(_) => DataOpcode::Text,
            Self::Binary(_) => DataOpcode::Binary,
        })
    }

    pub(super) fn as_bytes(&self) -> &[u8] {
        match self {
            Self::Text(text) => text.as_bytes(),
            Self::Binary(bytes) => bytes,
        }
    }
}

// Only codes permitted on the wire can reach a Close frame. The locally
// reported codes 1005 and 1006 belong to Closed::code (RFC 6455 §§7.1.5, 7.4).
#[derive(Debug, PartialEq, Eq)]
struct CloseCode(u16);

impl TryFrom<u16> for CloseCode {
    type Error = ProtocolError;

    fn try_from(code: u16) -> Result<Self, Self::Error> {
        // RFC 6455 §§7.4.1–7.4.2 and the IANA WebSocket Close Code Number
        // registry (1012–1014). No extension-specific codes are negotiated.
        match code {
            1000..=1003 | 1007..=1014 | 3000..=4999 => Ok(Self(code)),
            _ => Err(ProtocolError::InvalidCloseCode),
        }
    }
}

/// Status carried in a Close frame (RFC 6455 §§5.5.1, 7.4). An empty Close
/// payload is represented by `None`.
///
/// ```compile_fail,E0616
/// use stratalith_websocket::CloseStatus;
/// let mut status = CloseStatus::new(1000, "").unwrap();
///
/// status.reason.push_str(&"a".repeat(124));
/// ```
#[derive(Debug, PartialEq, Eq)]
pub struct CloseStatus {
    code: CloseCode,
    reason: String,
}

impl CloseStatus {
    /// The two-byte code leaves at most 123 bytes for the UTF-8 reason
    /// (RFC 6455 §§5.5, 5.5.1, 7.4).
    ///
    /// ```
    /// use stratalith_websocket::{CloseStatus, ProtocolError};
    /// let reserved_code = 1006;
    ///
    /// let status = CloseStatus::new(reserved_code, "");
    ///
    /// assert_eq!(status, Err(ProtocolError::InvalidCloseCode));
    /// ```
    pub fn new(code: u16, reason: &str) -> Result<Self, ProtocolError> {
        Self::from_code(CloseCode::try_from(code)?, reason)
    }

    fn from_code(code: CloseCode, reason: &str) -> Result<Self, ProtocolError> {
        if reason.len() > 123 {
            return Err(ProtocolError::ControlFrameTooLarge);
        }
        Ok(Self {
            code,
            reason: reason.into(),
        })
    }

    /// ```
    /// use stratalith_websocket::CloseStatus;
    /// let status = CloseStatus::new(4000, "signed out")?;
    ///
    /// let code = status.code();
    ///
    /// assert_eq!(code, 4000);
    /// # Ok::<(), stratalith_websocket::ProtocolError>(())
    /// ```
    pub fn code(&self) -> u16 {
        self.code.0
    }

    /// ```
    /// use stratalith_websocket::CloseStatus;
    /// let status = CloseStatus::new(1000, "完了")?;
    ///
    /// let reason = status.reason();
    ///
    /// assert_eq!(reason, "完了");
    /// # Ok::<(), stratalith_websocket::ProtocolError>(())
    /// ```
    pub fn reason(&self) -> &str {
        &self.reason
    }

    pub(super) fn payload(&self) -> Vec<u8> {
        let mut payload = Vec::with_capacity(2 + self.reason.len());
        payload.extend_from_slice(&self.code().to_be_bytes());
        payload.extend_from_slice(self.reason.as_bytes());
        payload
    }

    fn read(payload: &[u8]) -> Result<Option<Self>, ProtocolError> {
        if payload.is_empty() {
            return Ok(None);
        }
        let (code, reason) = payload
            .split_first_chunk::<2>()
            .ok_or(ProtocolError::InvalidClosePayload)?;
        let code = CloseCode::try_from(u16::from_be_bytes(*code))?;
        let reason = str::from_utf8(reason).map_err(|_| ProtocolError::InvalidUtf8)?;
        Self::from_code(code, reason).map(Some)
    }
}

pub(super) enum Incoming {
    Event(Event),
    Close {
        status: Option<CloseStatus>,
        payload: Vec<u8>,
    },
}

// RFC 6455 §§5.4, 5.6, 8.1. The text cursor leaves up to three bytes of an
// unfinished UTF-8 character for validation with the following fragment.
pub(super) enum Fragments {
    Idle,
    Text { bytes: Vec<u8>, valid_up_to: usize },
    Binary(Vec<u8>),
}

impl Fragments {
    pub(super) fn receive(
        &mut self,
        input: &mut &[u8],
        expect_mask: bool,
        max_message_size: usize,
    ) -> Result<Option<Incoming>, ProtocolError> {
        loop {
            let mut rest = *input;
            let Some(header) = FrameHeader::read(&mut rest, expect_mask)? else {
                return Ok(None);
            };
            self.check_header(&header, max_message_size)?;
            let Some((payload_data, tail)) = rest.split_at_checked(header.payload_length) else {
                return Ok(None);
            };
            *input = tail;
            match header.opcode {
                Opcode::Control(opcode) => {
                    let mut payload = Vec::new();
                    header.append_payload(payload_data, &mut payload);
                    return Ok(Some(match opcode {
                        ControlOpcode::Close => Incoming::Close {
                            status: CloseStatus::read(&payload)?,
                            payload,
                        },
                        ControlOpcode::Ping => Incoming::Event(Event::Ping(payload)),
                        ControlOpcode::Pong => Incoming::Event(Event::Pong(payload)),
                    }));
                }
                Opcode::Data(DataOpcode::Text) => {
                    *self = Self::Text {
                        bytes: Vec::new(),
                        valid_up_to: 0,
                    }
                }
                Opcode::Data(DataOpcode::Binary) => *self = Self::Binary(Vec::new()),
                Opcode::Continuation => {}
            }
            if let Some(message) = self.append(&header, payload_data)? {
                return Ok(Some(Incoming::Event(Event::Message(message))));
            }
        }
    }

    fn check_header(&self, header: &FrameHeader, limit: usize) -> Result<(), ProtocolError> {
        // RFC 6455 §§5.4, 10.4. Reject an oversized declaration before
        // buffering its payload, including continuations of an existing message.
        let accumulated = match (header.opcode, self) {
            (Opcode::Control(_), _) => return Ok(()),
            (Opcode::Continuation, Self::Idle) => {
                return Err(ProtocolError::UnexpectedContinuation);
            }
            (Opcode::Data(_), Self::Idle) => 0,
            (Opcode::Data(_), _) => return Err(ProtocolError::ExpectedContinuation),
            (Opcode::Continuation, Self::Binary(bytes) | Self::Text { bytes, .. }) => bytes.len(),
        };
        if header.payload_length > limit - accumulated {
            return Err(ProtocolError::MessageTooBig);
        }
        Ok(())
    }

    fn append(
        &mut self,
        header: &FrameHeader,
        payload: &[u8],
    ) -> Result<Option<Message>, ProtocolError> {
        let message = match self {
            Self::Text { bytes, valid_up_to } => {
                header.append_payload(payload, bytes);
                if !header.fin {
                    match str::from_utf8(&bytes[*valid_up_to..]) {
                        Ok(_) => *valid_up_to = bytes.len(),
                        Err(e) if e.error_len().is_none() => *valid_up_to += e.valid_up_to(),
                        Err(_) => return Err(ProtocolError::InvalidUtf8),
                    }
                    return Ok(None);
                }
                Message::Text(
                    String::from_utf8(mem::take(bytes)).map_err(|_| ProtocolError::InvalidUtf8)?,
                )
            }
            Self::Binary(bytes) => {
                header.append_payload(payload, bytes);
                if !header.fin {
                    return Ok(None);
                }
                Message::Binary(mem::take(bytes))
            }
            Self::Idle => unreachable!("data frames start or continue a message"),
        };
        *self = Self::Idle;
        Ok(Some(message))
    }
}

#[cfg(test)]
mod tests {
    use super::{CloseStatus, Event, Fragments, Incoming, Message};
    use crate::ProtocolError;
    use alloc::{string::String, vec::Vec};

    // RFC 6455 §§7.4.1–7.4.2. These codes cannot appear on the wire.
    #[test]
    fn reserved_and_unassigned_close_codes_fail_at_construction() {
        let invalid = [999, 1004, 1005, 1006, 1015, 1016, 2999, 5000];

        for code in invalid {
            let status = CloseStatus::new(code, "");

            assert_eq!(status, Err(ProtocolError::InvalidCloseCode), "{code}");
        }
    }

    // RFC 6455 §§5.5, 5.5.1. Two of the 125 payload bytes carry the code.
    #[test]
    fn close_reason_limit_counts_utf8_bytes_at_construction() {
        let longest = "é".repeat(61) + "x";
        let oversized = "é".repeat(62);

        let accepted = CloseStatus::new(1000, &longest).unwrap();
        let rejected = CloseStatus::new(1000, &oversized);

        assert_eq!(accepted.reason(), longest);
        assert_eq!(rejected, Err(ProtocolError::ControlFrameTooLarge));
    }

    // RFC 6455 §5.4. An empty continuation with FIN completes the fragmented
    // message before the following message begins.
    #[test]
    fn empty_fragments_and_adjacent_messages_have_distinct_boundaries() {
        let mut fragments = Fragments::Idle;
        let mut input = b"\x02\0\x00\0\x80\0\x81\0".as_slice();

        let binary = fragments.receive(&mut input, false, 0).unwrap();
        let text = fragments.receive(&mut input, false, 0).unwrap();

        let Some(Incoming::Event(binary)) = binary else {
            panic!("expected binary message")
        };
        let Some(Incoming::Event(text)) = text else {
            panic!("expected text message")
        };
        assert_eq!(binary, Event::Message(Message::Binary(Vec::new())));
        assert_eq!(text, Event::Message(Message::Text(String::new())));
        assert!(input.is_empty());
    }
}
