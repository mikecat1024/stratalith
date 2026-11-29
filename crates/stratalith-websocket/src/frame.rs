use alloc::vec::Vec;

use crate::ProtocolError;

// RFC 6455 §§5.2, 5.4–5.6. A continuation carries no message type of its own.
#[derive(Clone, Copy)]
pub(super) enum DataOpcode {
    Text,
    Binary,
}

#[derive(Clone, Copy)]
pub(super) enum ControlOpcode {
    Close,
    Ping,
    Pong,
}

#[derive(Clone, Copy)]
pub(super) enum Opcode {
    Continuation,
    Data(DataOpcode),
    Control(ControlOpcode),
}

impl Opcode {
    fn from_bits(bits: u8) -> Result<Self, ProtocolError> {
        match bits {
            0 => Ok(Self::Continuation),
            1 => Ok(Self::Data(DataOpcode::Text)),
            2 => Ok(Self::Data(DataOpcode::Binary)),
            8 => Ok(Self::Control(ControlOpcode::Close)),
            9 => Ok(Self::Control(ControlOpcode::Ping)),
            10 => Ok(Self::Control(ControlOpcode::Pong)),
            _ => Err(ProtocolError::ReservedOpcode),
        }
    }

    fn bits(self) -> u8 {
        match self {
            Self::Continuation => 0,
            Self::Data(DataOpcode::Text) => 1,
            Self::Data(DataOpcode::Binary) => 2,
            Self::Control(ControlOpcode::Close) => 8,
            Self::Control(ControlOpcode::Ping) => 9,
            Self::Control(ControlOpcode::Pong) => 10,
        }
    }
}

pub(super) struct FrameHeader {
    pub fin: bool,
    pub opcode: Opcode,
    pub payload_length: usize,
    masking_key: Option<[u8; 4]>,
}

impl FrameHeader {
    // RFC 6455 §§5.1–5.3: the role determines MASK on every frame, and
    // payload lengths must use the shortest available network-byte-order form.
    pub(super) fn read(
        input: &mut &[u8],
        expect_mask: bool,
    ) -> Result<Option<Self>, ProtocolError> {
        let Some(([first, second], mut rest)) = input.split_first_chunk::<2>() else {
            return Ok(None);
        };
        let fin = first & 0x80 != 0;
        if first & 0x70 != 0 {
            return Err(ProtocolError::ReservedBits);
        }
        let opcode = Opcode::from_bits(first & 0x0f)?;
        let mask = second & 0x80 != 0;
        if mask != expect_mask {
            return Err(ProtocolError::IncorrectMask);
        }
        let length = second & 0x7f;
        if matches!(opcode, Opcode::Control(_)) {
            if !fin {
                return Err(ProtocolError::FragmentedControlFrame);
            }
            if length > 125 {
                return Err(ProtocolError::ControlFrameTooLarge);
            }
        }
        let payload_length = match length {
            126 => {
                let Some((len, tail)) = rest.split_first_chunk::<2>() else {
                    return Ok(None);
                };
                rest = tail;
                let len = u16::from_be_bytes(*len);
                if len < 126 {
                    return Err(ProtocolError::InvalidPayloadLength);
                }
                usize::from(len)
            }
            127 => {
                let Some((len, tail)) = rest.split_first_chunk::<8>() else {
                    return Ok(None);
                };
                rest = tail;
                let len = u64::from_be_bytes(*len);
                if !(65536..=0x7fff_ffff_ffff_ffff).contains(&len) {
                    return Err(ProtocolError::InvalidPayloadLength);
                }
                usize::try_from(len).map_err(|_| ProtocolError::MessageTooBig)?
            }
            _ => usize::from(length),
        };
        let masking_key = if mask {
            let Some((key, tail)) = rest.split_first_chunk::<4>() else {
                return Ok(None);
            };
            rest = tail;
            Some(*key)
        } else {
            None
        };
        *input = rest;
        Ok(Some(Self {
            fin,
            opcode,
            payload_length,
            masking_key,
        }))
    }

    pub(super) fn append_payload(&self, payload_data: &[u8], dest: &mut Vec<u8>) {
        append_payload(dest, payload_data, self.masking_key);
    }
}

// RFC 6455 §§5.2–5.3. Mask only the newly appended payload, starting at key
// index zero for every frame, including empty frames and automatic replies.
fn append_payload(out: &mut Vec<u8>, payload_data: &[u8], masking_key: Option<[u8; 4]>) {
    let start = out.len();
    out.extend_from_slice(payload_data);
    if let Some(key) = masking_key {
        for (i, byte) in out[start..].iter_mut().enumerate() {
            *byte ^= key[i % 4];
        }
    }
}

pub(super) fn write(
    out: &mut Vec<u8>,
    fin: bool,
    opcode: Opcode,
    payload_data: &[u8],
    masking_key: Option<[u8; 4]>,
) {
    let mask = if masking_key.is_some() { 0x80 } else { 0 };
    out.push(opcode.bits() | if fin { 0x80 } else { 0 });
    match payload_data.len() {
        len @ 0..=125 => out.push(mask | len as u8),
        len @ 126..=65535 => {
            out.push(mask | 126);
            out.extend_from_slice(&(len as u16).to_be_bytes());
        }
        len => {
            out.push(mask | 127);
            out.extend_from_slice(&(len as u64).to_be_bytes());
        }
    }
    if let Some(key) = masking_key {
        out.extend_from_slice(&key);
    }
    append_payload(out, payload_data, masking_key);
}

#[cfg(test)]
mod tests {
    use super::{DataOpcode, Opcode, write};
    use alloc::{vec, vec::Vec};

    // RFC 6455 §§5.2, 5.7 require the shortest network-byte-order encoding.
    #[test]
    fn writes_the_minimal_payload_length_at_each_boundary() {
        for (size, header) in [
            (0, &b"\x82\0"[..]),
            (125, &b"\x82\x7d"[..]),
            (126, &b"\x82\x7e\x00\x7e"[..]),
            (65535, &b"\x82\x7e\xff\xff"[..]),
            (65536, &b"\x82\x7f\x00\x00\x00\x00\x00\x01\x00\x00"[..]),
        ] {
            let payload = vec![0xa5; size];
            let mut wire = Vec::new();

            write(
                &mut wire,
                true,
                Opcode::Data(DataOpcode::Binary),
                &payload,
                None,
            );

            assert_eq!(&wire[..header.len()], header);
            assert_eq!(&wire[header.len()..], payload);
        }
    }
}
