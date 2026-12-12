#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, utf8::*};

#[cfg(verus_keep_ghost)]
verus! {
// Relate the exceptional second-byte ranges to Unicode's scalar bounds.
proof fn limits(a: u8, b: u8, c: u8, d: u8)
    by (bit_vector)
    ensures
        codepoint_width_1(a) <= 0x7f,
        codepoint_width_2(a, b) < 0x800,
        0xc0 <= a <= 0xdf ==> (codepoint_width_2(a, b) >= 0x80) == (a >= 0xc2),
        0xe0 <= a <= 0xef && 0x80 <= b <= 0xbf ==>
            (codepoint_width_3(a, b, c) >= 0x800 && not_surrogate(codepoint_width_3(a, b, c)))
                == ((a != 0xe0 || b >= 0xa0) && (a != 0xed || b <= 0x9f)),
        0xf0 <= a <= 0xf7 && 0x80 <= b <= 0xbf ==>
            (0x10000 <= codepoint_width_4(a, b, c, d) <= 0x10ffff)
                == (a <= 0xf4 && (a != 0xf0 || b >= 0x90) && (a != 0xf4 || b <= 0x8f)),
{}
}

#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == is_continuation_byte(b)))]
fn continuation(b: u8) -> bool {
    0x80 <= b && b <= 0xbf
}

// Zero denotes an invalid or incomplete scalar.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires bytes.len() > 0,
    ensures (r != 0) == valid_first_scalar(bytes@), r <= bytes.len(),
        r != 0 ==> r == length_of_first_scalar(bytes@),
))]
fn width(bytes: &[u8]) -> usize {
    let first = bytes[0];
    #[cfg(verus_keep_ghost)]
    proof! {
        limits(first, if bytes.len() >= 2 { bytes@[1] } else { 0 },
            if bytes.len() >= 3 { bytes@[2] } else { 0 },
            if bytes.len() >= 4 { bytes@[3] } else { 0 });
    }
    if first < 0x80 {
        return 1;
    }
    if bytes.len() < 2 || first < 0xc2 || first > 0xf4 {
        return 0;
    }
    let second = bytes[1];
    if !continuation(second) {
        return 0;
    }
    if first < 0xe0 {
        return 2;
    }
    if bytes.len() < 3 || !continuation(bytes[2]) {
        return 0;
    }
    if first < 0xf0 {
        return if (first == 0xe0 && second < 0xa0) || (first == 0xed && second > 0x9f) {
            0
        } else {
            3
        };
    }
    if bytes.len() < 4 || !continuation(bytes[3])
        || (first == 0xf0 && second < 0x90) || (first == 0xf4 && second > 0x8f)
    {
        return 0;
    }
    4
}

#[cfg(verus_keep_ghost)]
verus! {
proof fn high_bits(a: u8, b: u8, c: u8, d: u8, e: u8, f: u8, g: u8, h: u8)
    by (bit_vector)
    ensures
        (((a as u64) | ((b as u64) << 8) | ((c as u64) << 16) | ((d as u64) << 24)
            | ((e as u64) << 32) | ((f as u64) << 40) | ((g as u64) << 48)
            | ((h as u64) << 56)) & 0x8080_8080_8080_8080u64 == 0)
        == (a < 128 && b < 128 && c < 128 && d < 128 && e < 128 && f < 128 && g < 128 && h < 128),
{}

proof fn ascii_prefix(s: Seq<u8>, n: int)
    requires 0 <= n <= s.len(), forall|j: int| 0 <= j < n ==> #[trigger] s[j] < 128,
    ensures valid_utf8(s) == valid_utf8(s.skip(n)),
    decreases n,
{
    if n == 0 {
        assert(s.skip(0) =~= s);
    } else {
        assert(s[0] < 128);
        assert(valid_first_scalar(s)) by { limits(s[0], 0, 0, 0); }
        assert(pop_first_scalar(s) =~= s.skip(1));
        assert forall|j: int| 0 <= j < n-1 implies #[trigger] s.skip(1)[j] < 128 by {
            assert(s.skip(1)[j] == s[j+1]);
        }
        ascii_prefix(s.skip(1), n-1);
        assert(s.skip(1).skip(n-1) =~= s.skip(n));
    }
}
}

// Test all eight high bits with one mask. The load uses ordinary slice
// accesses and does not require an aligned address.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires b.len() >= 8,
    ensures r ==> forall|j: int| 0 <= j < 8 ==> #[trigger] b@[j] < 128,
))]
fn ascii8(b: &[u8]) -> bool {
    let word = (b[0] as u64)
        | ((b[1] as u64) << 8)
        | ((b[2] as u64) << 16)
        | ((b[3] as u64) << 24)
        | ((b[4] as u64) << 32)
        | ((b[5] as u64) << 40)
        | ((b[6] as u64) << 48)
        | ((b[7] as u64) << 56);
    #[cfg(verus_keep_ghost)]
    proof! { high_bits(b@[0], b@[1], b@[2], b@[3], b@[4], b@[5], b@[6], b@[7]); }
    word & 0x8080_8080_8080_8080 == 0
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires b.len() >= 16,
    ensures r ==> valid_utf8(b@) == valid_utf8(b@.skip(16)),
))]
fn ascii16(b: &[u8]) -> bool {
    let tail = b.split_at(8).1;
    let ascii = ascii8(b) & ascii8(tail);
    #[cfg(verus_keep_ghost)]
    proof! {
        if ascii {
            assert forall|j: int| 0 <= j < 16 implies #[trigger] b@[j] < 128 by {
                if j >= 8 { assert(tail@[j-8] == b@[j]); }
            }
            ascii_prefix(b@, 16);
        }
    }
    ascii
}

#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == valid_utf8(bytes@)))]
fn valid(bytes: &[u8]) -> bool {
    let mut rest = bytes;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant valid_utf8(bytes@) == valid_utf8(rest@),
        decreases rest.len(),
    ))]
    while !rest.is_empty() {
        if rest[0] < 128 && rest.len() >= 16 && ascii16(rest) {
            rest = rest.split_at(16).1;
            #[cfg(verus_keep_ghost)]
            proof_decl! { let ghost limit = rest.len(); }
            #[cfg_attr(verus_keep_ghost, verus_spec(
                invariant valid_utf8(bytes@) == valid_utf8(rest@), rest.len() <= limit,
                decreases rest.len(),
            ))]
            while rest.len() >= 16 && ascii16(rest) {
                rest = rest.split_at(16).1;
            }
            continue;
        }
        let len = width(rest);
        if len == 0 {
            return false;
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost prior = rest@; }
        rest = rest.split_at(len).1;
        #[cfg(verus_keep_ghost)]
        proof! { assert(rest@ =~= pop_first_scalar(prior)); }
    }
    true
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.is_ok() == valid_utf8(bytes@),
        r.is_ok() ==> encode_utf8(r.unwrap()@) == bytes@,
        r.is_err() ==> r == Err("invalid UTF-8 string"),
))]
pub(super) fn checked(bytes: &[u8]) -> Result<&str, &'static str> {
    if !valid(bytes) {
        return Err("invalid UTF-8 string");
    }
    // SAFETY: valid consumed the entire immutable slice as complete UTF-8 scalars.
    Ok(unsafe { str::from_utf8_unchecked(bytes) })
}

#[cfg(test)]
mod tests {
    use super::{checked, valid};

    fn compare(bytes: &[u8]) {
        let expected = std::str::from_utf8(bytes);
        assert_eq!(valid(bytes), expected.is_ok(), "{bytes:02x?}");
        assert_eq!(checked(bytes).ok(), expected.ok());
    }

    #[test]
    fn every_unicode_scalar_matches_the_standard_decoder() {
        compare(b"");
        for ch in char::MIN..=char::MAX {
            compare(ch.encode_utf8(&mut [0; 4]).as_bytes());
        }
    }

    #[test]
    fn ascii_runs_stop_at_each_non_ascii_byte() {
        for offset in 0..=65 {
            let mut bytes = vec![b'a'; offset];
            bytes.extend_from_slice("🌱猫".as_bytes());
            bytes.extend_from_slice(&[b'z'; 32]);
            for start in 0..=offset.min(7) {
                compare(&bytes[start..]);
            }
            for end in offset..offset + 8 {
                compare(&bytes[..end]);
            }
            for bad in 0x80..=0xff {
                bytes[offset] = bad;
                compare(&bytes);
            }
        }
        for len in 0..=128 {
            compare(&[b'a'; 128][..len]);
        }
    }

    #[test]
    fn malformed_prefixes_and_continuations_match_the_standard_decoder() {
        for a in 0..=255 {
            compare(&[a]);
            for b in 0..=255 {
                compare(&[a, b]);
                compare(&[a, b, 0x80]);
                compare(&[a, b, 0xbf, 0x80]);
                compare(&[0xe1, a, b]);
                compare(&[0xf1, 0xbf, a, b]);
            }
            compare(&[b'x', 0xe7, 0x8c, 0xab, 0xf4, 0x8f, 0xbf, a, b'y']);
        }
    }
}
