use alloc::string::String;

const ALPHABET: &[u8; 64] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
const GUID: &[u8; 36] = b"258EAFA5-E914-47DA-95CA-C5AB0DC85B11";

pub(super) struct SecWebSocketKey([u8; 24]);
pub(super) struct SecWebSocketAccept(String);

impl SecWebSocketAccept {
    pub(super) fn as_bytes(&self) -> &[u8] {
        self.0.as_bytes()
    }
}

impl SecWebSocketKey {
    // RFC 6455 §4.1: the nonce is 16 bytes before base64 encoding.
    pub(super) fn from_nonce(nonce: [u8; 16]) -> Self {
        Self(
            base64(&nonce)
                .as_bytes()
                .try_into()
                .expect("16 bytes encode to 24"),
        )
    }

    // RFC 6455 §§4.2.1, 4.3: 22 base64 characters and two padding bytes
    // decode to 16 bytes. The challenge uses the original encoded spelling.
    pub(super) fn parse(value: &[u8]) -> Option<Self> {
        let key: [u8; 24] = value.try_into().ok()?;
        (key[22..] == *b"==" && key[..22].iter().all(|c| ALPHABET.contains(c))).then_some(Self(key))
    }

    pub(super) fn as_str(&self) -> &str {
        core::str::from_utf8(&self.0).expect("base64 is ASCII")
    }

    // RFC 6455 §4.2.2 and §10.8: SHA-1 is used only for this fixed 60-byte
    // challenge. Padding it per FIPS 180-4 §5.1.1 produces exactly two blocks.
    pub(super) fn accept(&self) -> SecWebSocketAccept {
        let mut padded = [0u8; 128];
        padded[..24].copy_from_slice(&self.0);
        padded[24..60].copy_from_slice(GUID);
        padded[60] = 0x80;
        padded[120..].copy_from_slice(&480u64.to_be_bytes());

        let mut hash = [0x67452301, 0xefcdab89, 0x98badcfe, 0x10325476, 0xc3d2e1f0];
        for block in padded.as_chunks::<64>().0 {
            compress(&mut hash, block);
        }
        let mut digest = [0u8; 20];
        for (bytes, word) in digest.chunks_exact_mut(4).zip(hash) {
            bytes.copy_from_slice(&word.to_be_bytes());
        }
        SecWebSocketAccept(base64(&digest))
    }
}

// FIPS 180-4 §6.1.2.
fn compress(hash: &mut [u32; 5], block: &[u8; 64]) {
    let mut words = [0u32; 80];
    for (word, bytes) in words.iter_mut().zip(block.as_chunks::<4>().0) {
        *word = u32::from_be_bytes(*bytes);
    }
    for i in 16..80 {
        words[i] = (words[i - 3] ^ words[i - 8] ^ words[i - 14] ^ words[i - 16]).rotate_left(1);
    }
    let [mut a, mut b, mut c, mut d, mut e] = *hash;
    for (i, word) in words.into_iter().enumerate() {
        let (f, k) = match i {
            0..20 => ((b & c) | (!b & d), 0x5a827999),
            20..40 => (b ^ c ^ d, 0x6ed9eba1),
            40..60 => ((b & c) | (b & d) | (c & d), 0x8f1bbcdc),
            _ => (b ^ c ^ d, 0xca62c1d6),
        };
        let next = a
            .rotate_left(5)
            .wrapping_add(f)
            .wrapping_add(e)
            .wrapping_add(k)
            .wrapping_add(word);
        [a, b, c, d, e] = [next, a, b.rotate_left(30), c, d];
    }
    for (slot, word) in hash.iter_mut().zip([a, b, c, d, e]) {
        *slot = slot.wrapping_add(word);
    }
}

// RFC 4648 §4, including padding for the final quantum.
fn base64(bytes: &[u8]) -> String {
    let mut output = String::with_capacity(bytes.len().div_ceil(3) * 4);
    for chunk in bytes.chunks(3) {
        let word = u32::from_be_bytes([
            0,
            chunk[0],
            *chunk.get(1).unwrap_or(&0),
            *chunk.get(2).unwrap_or(&0),
        ]);
        for (i, shift) in [18, 12, 6, 0].into_iter().enumerate() {
            output.push(if i <= chunk.len() {
                ALPHABET[((word >> shift) & 63) as usize] as char
            } else {
                '='
            });
        }
    }
    output
}

#[cfg(test)]
mod tests {
    use super::SecWebSocketKey;

    // RFC 6455 §§4.1, 4.2.2 derive Sec-WebSocket-Accept from the encoded key.
    #[test]
    fn accept_matches_the_challenge_for_each_key() {
        for (encoded, expected) in [
            ("dGhlIHNhbXBsZSBub25jZQ==", "s3pPLMBiTxaQ9kYGzzhZRbK+xOo="),
            ("AAAAAAAAAAAAAAAAAAAAAA==", "ICX+Yqv66kxgM0FcWaLWlFLwTAI="),
        ] {
            let key = SecWebSocketKey::parse(encoded.as_bytes()).unwrap();

            let accept = key.accept();

            assert_eq!(accept.as_bytes(), expected.as_bytes());
        }
    }
}
