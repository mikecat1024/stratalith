#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {
pub(super) closed spec fn column(s: Seq<u8>, start: int, n: int) -> int
    decreases n
{
    if n <= 0 { start }
    else {
        let c = column(s, start, n - 1);
        if s[n - 1] == 9 { 4 * (c / 4 + 1) } else { c + 1 }
    }
}

pub(super) closed spec fn prefix(s: Seq<u8>, n: int) -> bool {
    &&& 0 <= n <= s.len()
    &&& forall|j: int| 0 <= j < n ==> #[trigger] s[j] == 32 || s[j] == 9
    &&& n == s.len() || (s[n] != 32 && s[n] != 9)
}
}

// Only the column modulo four matters at a tab stop. A line of tabs
// can expand past usize::MAX columns on wasm32, even if its bytes fit.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures (exists|n: int| prefix(bytes@, n)),
        forall|n: int| #[trigger] prefix(bytes@, n) ==> {
        let width = column(bytes@, base + spaces, n) - base;
        r == if width <= usize::MAX { width } else { usize::MAX as int }
    },
))]
pub(super) fn indentation(bytes: &[u8], base: usize, spaces: usize) -> usize {
    let mut width = spaces;
    let mut i = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= bytes.len(),
            forall|j: int| 0 <= j < i ==> #[trigger] bytes[j] == 32 || bytes[j] == 9,
            width <= column(bytes@, base + spaces, i as int) - base,
            width < usize::MAX ==> width == column(bytes@, base + spaces, i as int) - base,
        decreases bytes.len() - i,
    ))]
    while i < bytes.len() && (bytes[i] == b' ' || bytes[i] == b'\t') {
        let add = if bytes[i] == b'\t' {
            4 - (base % 4 + width % 4) % 4
        } else {
            1
        };
        width = width.saturating_add(add);
        i += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(prefix(bytes@, i as int));
        assert forall|n: int| #[trigger] prefix(bytes@, n) implies n == i by {
            if n > i { assert(bytes@[i as int] == 32 || bytes@[i as int] == 9); }
            if n < i { assert(bytes@[n] == 32 || bytes@[n] == 9); }
        }
    }
    width
}

// A block marker consists of ASCII punctuation or digits. The caller may
// skip the indent, the marker and part of the following whitespace.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires base + amount <= usize::MAX, spaces < 4,
        exists|n: int| 0 <= n <= bytes.len() && #[trigger] column(bytes@, base + spaces, n) >= base + amount
            && (forall|j: int| 0 <= j < n ==> bytes[j] < 128),
    ensures
        r.0 <= bytes.len(), r.1 < 4,
        forall|j: int| 0 <= j < r.0 ==> bytes[j] < 128,
        column(bytes@, base + spaces, r.0 as int) == base + amount + r.1,
        r.0 > 0 ==> column(bytes@, base + spaces, r.0 - 1) < base + amount,
))]
pub(super) fn skip(bytes: &[u8], base: usize, spaces: usize, amount: usize) -> (usize, usize) {
    if amount <= spaces {
        return (0, spaces - amount);
    }
    let mut i = 0usize;
    let mut used = spaces;
    #[cfg(verus_keep_ghost)]
    #[verifier::spec]
    let limit: int;
    #[cfg(verus_keep_ghost)]
    proof! {
        limit = choose|n: int| 0 <= n <= bytes.len() && #[trigger] column(bytes@, base + spaces, n) >= base + amount
            && (forall|j: int| 0 <= j < n ==> bytes[j] < 128);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            base + amount <= usize::MAX,
            i < limit <= bytes.len(),
            forall|j: int| 0 <= j < limit ==> bytes[j] < 128,
            column(bytes@, base + spaces, limit) >= base + amount,
            used < amount,
            column(bytes@, base + spaces, i as int) == base + used,
        decreases bytes.len() - i,
    ))]
    loop {
        let width = if bytes[i] == b'\t' {
            4 - (base + used) % 4
        } else {
            1
        };
        let remaining = amount - used;
        if width >= remaining {
            return (i + 1, width - remaining);
        }
        used += width;
        i += 1;
    }
}
