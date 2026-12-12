// Input comes from str::as_bytes. Continuations have the prefix 10.
// Only four-byte scalars (lead >= 0xf0) need a surrogate pair.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {
pub(crate) closed spec fn units(s: Seq<u8>, n: int) -> int
    decreases n
{
    if n <= 0 { 0 } else {
        let b = s[n - 1];
        units(s, n - 1) + if b >= 240 { 2int } else if 128 <= b < 192 { 0 } else { 1 }
    }
}

pub(crate) closed spec fn hit(s: Seq<u8>, n: int, target: usize) -> bool {
    0 <= n <= s.len() && (n == s.len() || s[n] < 128 || s[n] >= 192)
        && units(s, n) == target
}

proof fn monotone(s: Seq<u8>, a: int, b: int)
    requires 0 <= a <= b <= s.len(),
    ensures units(s, a) <= units(s, b),
    decreases b - a,
{
    if a < b { monotone(s, a, b - 1); }
}
}

// Rust slices of bytes occupy at most isize::MAX bytes.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires 2 * bytes.len() <= usize::MAX,
    ensures
        r.is_some() ==> hit(bytes@, r.unwrap() as int, target),
        r.is_none() ==> forall|j: int| !hit(bytes@, j, target),
))]
pub(crate) fn byte_offset(bytes: &[u8], target: usize) -> Option<usize> {
    let mut i = 0usize;
    let mut count = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            2 * bytes.len() <= usize::MAX,
            i <= bytes.len(),
            count <= 2 * i,
            count == units(bytes@, i as int),
            forall|j: int| j < i ==> !hit(bytes@, j, target),
        decreases bytes.len() - i,
    ))]
    while i < bytes.len() {
        if count > target {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert forall|j: int| !hit(bytes@, j, target) by {
                    if i <= j <= bytes.len() { monotone(bytes@, i as int, j); }
                }
            }
            return None;
        }
        let b = bytes[i];
        if b < 128 || b >= 192 {
            if count == target {
                return Some(i);
            }
            count += if b >= 240 { 2 } else { 1 };
        }
        i += 1;
    }
    if count == target { Some(i) } else { None }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires 2 * bytes.len() <= usize::MAX, end <= bytes.len(),
    ensures r == units(bytes@, end as int),
))]
pub(crate) fn offset(bytes: &[u8], end: usize) -> usize {
    let mut count = 0usize;
    let mut i = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            2 * bytes.len() <= usize::MAX,
            i <= end <= bytes.len(),
            count <= 2 * i,
            count == units(bytes@, i as int),
        decreases end - i,
    ))]
    while i < end {
        let b = bytes[i];
        if b < 128 || b >= 192 {
            count += if b >= 240 { 2 } else { 1 };
        }
        i += 1;
    }
    count
}

#[cfg(verus_keep_ghost)]
verus! {
proof fn strict(s: Seq<u8>, a: int, b: int)
    requires 0 <= a < b <= s.len(), s[a] < 128 || s[a] >= 192,
    ensures units(s, a) < units(s, b),
{
    monotone(s, a + 1, b);
}

pub(crate) fn round_trip(bytes: &[u8], end: usize) -> (r: usize)
    requires
        2 * bytes.len() <= usize::MAX,
        end <= bytes.len(),
        end == bytes.len() || bytes[end as int] < 128 || bytes[end as int] >= 192,
    ensures r == units(bytes@, end as int),
{
    let target = offset(bytes, end);
    let result = byte_offset(bytes, target);
    assert(hit(bytes@, end as int, target));
    assert(result.is_some());
    let j = result.unwrap();
    if j < end { proof { strict(bytes@, j as int, end as int); } }
    if end < j { proof { strict(bytes@, end as int, j as int); } }
    assert(j == end);
    target
}
}

#[cfg(verus_keep_ghost)]
use vstd::utf8::*;

#[cfg(verus_keep_ghost)]
verus! {
// Relate the byte counter to UTF-16 defined on Unicode scalars.
pub(crate) closed spec fn utf16_len(s: Seq<char>) -> int
    decreases s.len()
{
    if s.len() == 0 { 0 } else {
        utf16_len(s.drop_last()) + if s.last() as u32 >= 0x10000 { 2int } else { 1 }
    }
}

proof fn same_prefix(a: Seq<u8>, b: Seq<u8>, n: int)
    requires 0 <= n <= a.len(), n <= b.len(), a.take(n) == b.take(n),
    ensures units(a, n) == units(b, n),
    decreases n,
{
    if n > 0 {
        assert(a.take(n-1) =~= b.take(n-1));
        assert(a[n-1] == a.take(n)[n-1]);
        assert(b[n-1] == b.take(n)[n-1]);
        same_prefix(a, b, n - 1);
    }
}

proof fn scalar_count(s: Seq<char>)
    ensures units(encode_utf8(s), encode_utf8(s).len() as int) == utf16_len(s),
    decreases s.len(),
{
    if s.len() > 0 {
        let prefix = s.drop_last();
        let c = s.last();
        let a = encode_utf8(prefix);
        let b = encode_utf8(s);
        let n = a.len() as int;
        scalar_count(prefix);
        assert(prefix.push(c) =~= s);
        encode_utf8_push(prefix, c);
        assert(a.take(n) =~= b.take(n));
        same_prefix(a, b, n);
        char_is_scalar(c);
        encode_utf8_first_scalar(seq![c]);
        assert(encode_utf8(seq![c]) =~= encode_scalar(c as u32)) by {
            encode_utf8_push(Seq::<char>::empty(), c);
            assert(Seq::<char>::empty().push(c) =~= seq![c]);
        }
        assert(units(b, n+1) == utf16_len(s));
        if b.len() > n+1 { assert(units(b, n+2) == utf16_len(s)); }
        if b.len() > n+2 { assert(units(b, n+3) == utf16_len(s)); }
        if b.len() > n+3 { assert(units(b, n+4) == utf16_len(s)); }
    }
}

pub(crate) proof fn prefix_count(s: Seq<char>, n: int)
    requires 0 <= n <= s.len(),
    ensures units(encode_utf8(s), encode_utf8(s.take(n)).len() as int) == utf16_len(s.take(n)),
{
    let prefix = s.take(n);
    let a = encode_utf8(prefix);
    let b = encode_utf8(s);
    scalar_count(prefix);
    assert(prefix + s.skip(n) =~= s);
    encode_utf8_concat(prefix, s.skip(n));
    assert(a.take(a.len() as int) =~= b.take(a.len() as int));
    same_prefix(a, b, a.len() as int);
}
}
