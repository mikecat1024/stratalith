use core::fmt;

#[derive(Debug, PartialEq, Eq)]
pub enum ProtocolError {
    ReservedBits,
    ReservedOpcode,
    IncorrectMask,
    InvalidPayloadLength,
    FragmentedControlFrame,
    ControlFrameTooLarge,
    UnexpectedContinuation,
    ExpectedContinuation,
    InvalidClosePayload,
    InvalidCloseCode,
    InvalidUtf8,
    MessageTooBig,
}

impl ProtocolError {
    pub(super) fn status_code(&self) -> u16 {
        // RFC 6455 §§7.1.7, 7.4.1, 8.1.
        match self {
            Self::InvalidUtf8 => 1007,
            Self::MessageTooBig => 1009,
            Self::ReservedBits
            | Self::ReservedOpcode
            | Self::IncorrectMask
            | Self::InvalidPayloadLength
            | Self::FragmentedControlFrame
            | Self::ControlFrameTooLarge
            | Self::UnexpectedContinuation
            | Self::ExpectedContinuation
            | Self::InvalidClosePayload
            | Self::InvalidCloseCode => 1002,
        }
    }
}

impl fmt::Display for ProtocolError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::ReservedBits => "nonzero reserved frame bits",
            Self::ReservedOpcode => "unknown frame opcode",
            Self::IncorrectMask => "incorrect masking direction",
            Self::InvalidPayloadLength => "invalid frame payload length encoding",
            Self::FragmentedControlFrame => "fragmented control frame",
            Self::ControlFrameTooLarge => "control frame payload exceeds 125 bytes",
            Self::UnexpectedContinuation => "continuation without a fragmented message",
            Self::ExpectedContinuation => "new data frame during a fragmented message",
            Self::InvalidClosePayload => "one-byte Close payload",
            Self::InvalidCloseCode => "invalid Close status code",
            Self::InvalidUtf8 => "invalid UTF-8 in WebSocket text",
            Self::MessageTooBig => "message exceeds the receive limit",
        })
    }
}

impl core::error::Error for ProtocolError {}
