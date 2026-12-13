// Scalar coordinates within the affected block. The caller selects the block.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires p + len <= usize::MAX,
    ensures
        p < at || (p == at && !downstream) ==> r == p,
        p > at || (p == at && downstream) ==> r == p + len,
        p <= r <= p + len,
))]
pub(crate) fn insert(p: usize, at: usize, len: usize, downstream: bool) -> usize {
    if p > at || (p == at && downstream) {
        p + len
    } else {
        p
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires start <= end,
    ensures
        p <= start ==> r == p,
        start <= p <= end ==> r == start,
        p >= end ==> r + (end - start) == p,
        r <= p,
))]
pub(crate) fn delete(p: usize, start: usize, end: usize) -> usize {
    if p <= start {
        p
    } else if p < end {
        start
    } else {
        p - (end - start)
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r.0 == (p > at || (p == at && downstream)),
        r.0 ==> r.1 + at == p,
        !r.0 ==> r.1 == p && p <= at,
))]
pub(crate) fn split(p: usize, at: usize, downstream: bool) -> (bool, usize) {
    if p > at || (p == at && downstream) {
        (true, p - at)
    } else {
        (false, p)
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires p + left_len <= usize::MAX,
    ensures r == left_len + p,
))]
pub(crate) fn join(p: usize, left_len: usize) -> usize {
    left_len + p
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r.is_some() == (start <= p && (p < start + len || (p == start + len && upstream))),
        r.is_some() ==> r.unwrap() <= len && start + r.unwrap() == p,
))]
pub(crate) fn local(p: usize, start: usize, len: usize, upstream: bool) -> Option<usize> {
    let offset = p.checked_sub(start)?;
    if offset < len || (offset == len && upstream) {
        Some(offset)
    } else {
        None
    }
}

// Intersect a block deletion with a leaf, including empty intersections.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires start <= end,
    ensures
        r.0 <= r.1 <= len,
        forall|i: int| #![trigger base + i] 0 <= i < len ==> (r.0 <= i < r.1 <==> start <= base + i < end),
))]
pub(crate) fn cut(start: usize, end: usize, base: usize, len: usize) -> (usize, usize) {
    (
        start.saturating_sub(base).min(len),
        end.saturating_sub(base).min(len),
    )
}

#[cfg(verus_keep_ghost)]
use vstd::{std_specs::iter::IteratorSpec, utf8::*};

#[cfg(verus_keep_ghost)]
verus! {
pub(crate) proof fn scalar_boundary(s: Seq<char>, n: int)
    requires 0 <= n <= s.len(),
    ensures is_char_boundary(encode_utf8(s), encode_utf8(s.take(n)).len() as int),
    decreases n,
{
    encode_utf8_valid_utf8(s);
    if n > 0 {
        encode_utf8_first_scalar(s);
        scalar_boundary(s.drop_first(), n-1);
        assert(s.take(n).drop_first() =~= s.drop_first().take(n-1));
        assert(pop_first_scalar(encode_utf8(s)) =~= encode_utf8(s.drop_first()));
    }
}
}

// Clamp a scalar offset to the end of the string. A Rust str's UTF-8
// representation necessarily fits in usize.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r <= text.len(),
        is_char_boundary(encode_utf8(text@), r as int),
        r == encode_utf8(text@.take(if scalar < text@.len() { scalar as int } else { text@.len() as int })).len(),
))]
pub(crate) fn byte_offset(text: &str, scalar: usize) -> usize {
    let mut chars = text.chars();
    let bytes = text.as_bytes();
    if scalar >= bytes.len() {
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(text@.take(text@.len() as int) =~= text@);
            scalar_boundary(text@, text@.len() as int);
        }
        return bytes.len();
    }
    let mut n = 0usize;
    let mut byte = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= scalar,
            n <= text@.len(),
            encode_utf8(text@).len() <= usize::MAX,
            chars.remaining() == text@.skip(n as int),
            byte == encode_utf8(text@.take(n as int)).len(),
            byte <= text.len(),
        decreases scalar - n,
    ))]
    while n < scalar {
        let Some(c) = chars.next() else {
            #[cfg(verus_keep_ghost)]
            proof! { scalar_boundary(text@, n as int); }
            return byte;
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(text@.take(n as int).push(c) =~= text@.take(n + 1));
            encode_utf8_push(text@.take(n as int), c);
            assert(text@.take(n + 1) + text@.skip(n + 1) =~= text@);
            encode_utf8_concat(text@.take(n + 1), text@.skip(n + 1));
        }
        byte += c.len_utf8();
        n += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! { scalar_boundary(text@, n as int); }
    byte
}
