//! Independent LZ blocks for append-only records. No record depends on a previous
//! block, so a suffix can be written without reading the stored prefix.

const MAX_BLOCK: usize = 1024 * 1024;

/// Return a smaller representation when available. Larger records stay raw.
///
/// ```
/// use deltalith_store::compression::compress;
/// let record = [42; 256];
///
/// let packed = compress(&record).unwrap();
///
/// assert!(packed.len() < record.len());
/// ```
pub fn compress(input: &[u8]) -> Option<Vec<u8>> {
    if input.len() > MAX_BLOCK || input.len() < 8 {
        return None;
    }
    let mut offsets = [usize::MAX; 512];
    let mut out = Vec::new();
    let mut literal = 0;
    let mut i = 0;
    while let Some(word) = input[i..].first_chunk::<4>() {
        let slot = u32::from_le_bytes(*word).wrapping_mul(0x9e3779b1) >> 23;
        let prev = std::mem::replace(&mut offsets[slot as usize], i);
        if prev >= i || i - prev > u16::MAX as usize || input[prev..prev + 4] != *word {
            i += 1;
            continue;
        }
        let mut len = 4;
        while len < 131 && i + len < input.len() && input[prev + len] == input[i + len] {
            len += 1;
        }
        literals(&mut out, &input[literal..i]);
        out.push(128 | (len - 4) as u8);
        out.extend(((i - prev) as u16).to_le_bytes());
        i += len;
        literal = i;
    }
    literals(&mut out, &input[literal..]);
    (out.len() < input.len()).then_some(out)
}

fn literals(out: &mut Vec<u8>, bytes: &[u8]) {
    for run in bytes.chunks(128) {
        out.push((run.len() - 1) as u8);
        out.extend(run);
    }
}

/// Decode a block, rejecting invalid distances, truncated runs and output
/// beyond the caller's limit or the block size limit.
///
/// ```
/// use deltalith_store::compression::{compress, decompress};
/// let packed = compress(&[42; 256]).unwrap();
///
/// let restored = decompress(&packed, 256).unwrap();
///
/// assert_eq!(restored, [42; 256]);
/// ```
pub fn decompress(mut bytes: &[u8], limit: usize) -> Option<Vec<u8>> {
    let limit = limit.min(MAX_BLOCK);
    let mut out = Vec::new();
    while let Some((&tag, rest)) = bytes.split_first() {
        if tag < 128 {
            let len = usize::from(tag) + 1;
            if out.len() + len > limit {
                return None;
            }
            let (run, tail) = rest.split_at_checked(len)?;
            out.extend_from_slice(run);
            bytes = tail;
        } else {
            let (word, tail) = rest.split_first_chunk::<2>()?;
            let distance = usize::from(u16::from_le_bytes(*word));
            let len = usize::from(tag & 127) + 4;
            if distance == 0 || distance > out.len() || out.len() + len > limit {
                return None;
            }
            // Overlap repeats the already decoded pattern.
            for _ in 0..len {
                out.push(out[out.len() - distance]);
            }
            bytes = tail;
        }
    }
    Some(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn long_literal_runs_and_overlapping_matches_round_trip() {
        let input: Vec<_> = (0..=255).chain(std::iter::repeat_n(7, 1000)).collect();
        let packed = compress(&input).unwrap();

        let result = decompress(&packed, input.len());

        assert_eq!(result, Some(input));
    }

    #[test]
    fn malformed_or_oversized_blocks_are_rejected() {
        for bytes in [
            &[1, 0][..],
            &[128, 1],
            &[128, 0, 0],
            &[128, 1, 0],
            &[0, 2, 255, 1, 0],
        ] {
            let limit = 100;

            let result = decompress(bytes, limit);

            assert_eq!(result, None);
        }
    }
}
