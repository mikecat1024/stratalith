//! Independent, lossless pages. Identical-width rows are stored by column,
//! so sequential edits share their fixed fields and arithmetic progressions.
//! Original row order, byte lengths and individual retry identities survive.

use crate::compression::{compress, decompress};
use std::collections::BTreeMap;

const ROWS: usize = 256;
const COLUMNS: usize = 1024;
const LIMIT: usize = 1024 * 1024;

fn number(out: &mut Vec<u8>, mut n: u64) {
    while n >= 128 {
        out.push(n as u8 | 128);
        n >>= 7;
    }
    out.push(n as u8);
}

fn take<'a>(input: &mut &'a [u8], n: usize) -> Option<&'a [u8]> {
    let (head, rest) = input.split_at_checked(n)?;
    *input = rest;
    Some(head)
}

fn read(input: &mut &[u8]) -> Option<u64> {
    let mut n = 0;
    for shift in (0..64).step_by(7) {
        let b = take(input, 1)?[0];
        if shift == 63 && b > 1 {
            return None;
        }
        n |= u64::from(b & 127) << shift;
        if b < 128 {
            return Some(n);
        }
    }
    None
}

fn count(input: &mut &[u8]) -> Option<usize> {
    usize::try_from(read(input)?).ok()
}

// An optional fixed-width ID immediately after the common five-byte prefix.
// The store never needs to interpret the remainder of a document operation.
fn write_ids(out: &mut Vec<u8>, rows: &[Vec<u8>]) -> usize {
    if !rows
        .iter()
        .all(|r| r.len() >= 33 && r.starts_with(b"STAU\x01"))
    {
        out.push(0);
        return 0;
    }
    out.push(1);
    let mut writers = Vec::<&[u8]>::new();
    let mut last = 0;
    for r in rows {
        let key = &r[5..21];
        if let Some(i) = writers.iter().position(|w| *w == key) {
            number(out, i as u64 + 1);
        } else {
            number(out, 0);
            out.extend(key);
            writers.push(key);
        }
        let seq = u64::from_le_bytes(r[21..29].try_into().unwrap());
        number(out, seq.wrapping_sub(last));
        last = seq;
        number(
            out,
            u64::from(u32::from_le_bytes(r[29..33].try_into().unwrap())),
        );
    }
    33
}

fn read_ids(input: &mut &[u8], rows: &mut [Vec<u8>]) -> Option<usize> {
    match take(input, 1)?[0] {
        0 => return Some(0),
        1 => {}
        _ => return None,
    }
    let mut writers = Vec::new();
    let mut last = 0u64;
    for row in rows {
        let index = count(input)?;
        let writer = if index == 0 {
            let key = take(input, 16)?;
            writers.push(key);
            key
        } else {
            *writers.get(index - 1)?
        };
        last = last.wrapping_add(read(input)?);
        let operation = u32::try_from(read(input)?).ok()?;
        row.extend(b"STAU\x01");
        row.extend(writer);
        row.extend(last.to_le_bytes());
        row.extend(operation.to_le_bytes());
    }
    Some(33)
}

fn columns(out: &mut Vec<u8>, group: &[&[u8]], width: usize) {
    if width > COLUMNS || group.len() < 4 {
        for row in group {
            out.extend(*row);
        }
        return;
    }
    // One template and a stride for each column. Only exceptions need
    // individual bytes. Wrapping deltas preserve carries across byte lanes.
    out.extend(group[0]);
    for col in 0..width {
        let delta = group[1][col].wrapping_sub(group[0][col]);
        out.push(delta);
        let mut prev = 1;
        for i in 2..group.len() {
            if group[i][col].wrapping_sub(group[i - 1][col]) != delta {
                out.push((i - prev) as u8);
                out.push(group[i][col]);
                prev = i;
            }
        }
        out.push(0);
    }
}

/// Pack up to 256 records. Pages larger than 1 MiB use the caller's raw path.
///
/// ```
/// use deltalith_store::page;
/// let rows=vec![vec![1;128];256];
///
/// let packed=page::encode(&rows).unwrap();
///
/// assert!(packed.len()<1024);
/// ```
pub fn encode(rows: &[Vec<u8>]) -> Option<Vec<u8>> {
    let total = rows
        .iter()
        .try_fold(0usize, |sum, r| sum.checked_add(r.len()))?;
    if rows.is_empty() || rows.len() > ROWS || total > LIMIT {
        return None;
    }
    let mut data = Vec::new();
    number(&mut data, rows.len() as u64);
    let skip = write_ids(&mut data, rows);
    let mut groups = BTreeMap::<usize, Vec<&[u8]>>::new();
    for row in rows {
        let body = &row[skip..];
        number(&mut data, body.len() as u64);
        groups.entry(body.len()).or_default().push(body);
    }
    for (width, group) in groups {
        columns(&mut data, &group, width);
    }
    let mut out = vec![1];
    if let Some(compressed) = compress(&data) {
        out.push(1);
        out.extend(compressed);
    } else {
        out.push(0);
        out.extend(data);
    }
    if out.len() > total {
        // High-entropy columns may have an exception for every row.
        // Cap their cost at one length per raw record.
        let mut plain = vec![1, 2];
        number(&mut plain, rows.len() as u64);
        for row in rows {
            number(&mut plain, row.len() as u64);
            plain.extend(row);
        }
        if plain.len() < out.len() {
            return Some(plain);
        }
    }
    Some(out)
}

fn expand(
    input: &mut &[u8],
    rows: &mut [Vec<u8>],
    group: &[usize],
    width: usize,
    skip: usize,
) -> Option<()> {
    if width > COLUMNS || group.len() < 4 {
        for &index in group {
            rows[index].extend(take(input, width)?);
        }
        return Some(());
    }
    let template = take(input, width)?;
    for &index in group {
        rows[index].resize(skip + width, 0);
    }
    for (col, &first) in template.iter().enumerate() {
        let delta = take(input, 1)?[0];
        let mut prev = 1;
        let mut change = usize::from(take(input, 1)?[0]);
        let mut value = first;
        for (i, &index) in group.iter().enumerate() {
            if change != 0 && i == prev + change {
                value = take(input, 1)?[0];
                change = usize::from(take(input, 1)?[0]);
                prev = i;
            }
            rows[index][skip + col] = value;
            value = value.wrapping_add(delta);
        }
        if change != 0 {
            return None;
        }
    }
    Some(())
}

/// Decode exactly one page, with a caller-specified limit on total row bytes.
///
/// ```
/// use deltalith_store::page;
/// let rows=vec![vec![42;64];8];
/// let packed=page::encode(&rows).unwrap();
///
/// let restored=page::decode(&packed,512);
///
/// assert_eq!(restored,Some(rows));
/// ```
pub fn decode(bytes: &[u8], limit: usize) -> Option<Vec<Vec<u8>>> {
    let decoded;
    let mut input = match bytes {
        [1, 0 | 2, rest @ ..] => rest,
        [1, 1, rest @ ..] => {
            decoded = decompress(rest, LIMIT)?;
            &decoded[..]
        }
        _ => return None,
    };
    let n = count(&mut input)?;
    if !(1..=ROWS).contains(&n) {
        return None;
    }
    if bytes[1] == 2 {
        let mut remaining = limit.min(LIMIT);
        let mut rows = Vec::with_capacity(n);
        for _ in 0..n {
            let length = count(&mut input)?;
            remaining = remaining.checked_sub(length)?;
            rows.push(take(&mut input, length)?.to_vec());
        }
        return input.is_empty().then_some(rows);
    }
    let mut rows = vec![Vec::new(); n];
    let skip = read_ids(&mut input, &mut rows)?;
    let mut remaining = limit.min(LIMIT).checked_sub(n * skip)?;
    let mut groups = BTreeMap::<usize, Vec<usize>>::new();
    for i in 0..n {
        let width = count(&mut input)?;
        remaining = remaining.checked_sub(width)?;
        groups.entry(width).or_default().push(i);
    }
    for (width, group) in groups {
        expand(&mut input, &mut rows, &group, width, skip)?;
    }
    input.is_empty().then_some(rows)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn mixed_widths_writers_and_sequence_wrap_round_trip() {
        let mut rows = Vec::new();
        for i in 0..=255u8 {
            let mut row = b"STAU\x01".to_vec();
            row.extend([i % 5; 16]);
            row.extend((u64::MAX - u64::from(i)).to_le_bytes());
            row.extend(u32::from(i).to_le_bytes());
            row.extend([i.wrapping_mul(i); 48]);
            row.extend(vec![5; usize::from(i % 4)]);
            rows.push(row);
        }
        let packed = encode(&rows).unwrap();

        let actual = decode(&packed, LIMIT);

        assert_eq!(actual, Some(rows));
    }

    #[test]
    fn incompressible_columns_cost_at_most_one_length_per_record() {
        let mut state = 27u32;
        let rows: Vec<Vec<u8>> = (0..256)
            .map(|_| {
                (0..1024)
                    .map(|_| {
                        state = state.wrapping_mul(1664525).wrapping_add(1013904223);
                        (state >> 24) as u8
                    })
                    .collect()
            })
            .collect();

        let encoded = encode(&rows).unwrap();
        let restored = decode(&encoded, 256 * 1024);
        let too_small = decode(&encoded, 256 * 1024 - 1);

        assert!(encoded.len() <= 4 + 256 * 1026);
        assert_eq!(restored, Some(rows));
        assert!(too_small.is_none());
    }

    #[test]
    fn truncated_or_oversized_pages_do_not_return_partial_records() {
        let rows = vec![vec![3; 120]; 256];
        let packed = encode(&rows).unwrap();

        let short = decode(&packed[..packed.len() - 1], LIMIT);
        let excess = decode(&packed, 120 * 256 - 1);

        assert!(short.is_none());
        assert!(excess.is_none());
    }
}
