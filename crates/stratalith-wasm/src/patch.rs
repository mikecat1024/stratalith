// Compare UTF-8 bytes, remembering only complete scalar boundaries.
// A mismatch can occur in the middle of a scalar on either side.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {
spec fn boundary(s: Seq<u8>, i: int) -> bool {
    0 <= i <= s.len() && (i == 0 || i == s.len() || s[i] < 128 || s[i] >= 192)
}

pub(super) closed spec fn reconstructs(a: Seq<u8>, b: Seq<u8>, p: int, x: int, y: int) -> bool {
    &&& 0 <= p <= x <= a.len()
    &&& 0 <= p <= y <= b.len()
    &&& boundary(a, p) && boundary(b, p) && boundary(a, x) && boundary(b, y)
    &&& a.subrange(0, p) + b.subrange(p, y) + a.subrange(x, a.len() as int) == b
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires i <= s.len(),
    ensures r == boundary(s@, i as int),
))]
fn at_boundary(s: &[u8], i: usize) -> bool {
    i == 0 || i == s.len() || s[i] < 128 || s[i] >= 192
}

// Return common start, end in the old document and end in the new one.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures reconstructs(a@, b@, r.0 as int, r.1 as int, r.2 as int),
))]
pub(super) fn bounds(a: &[u8], b: &[u8]) -> (usize, usize, usize) {
    let mut p = 0usize;
    let mut i = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            p <= i <= a.len(), i <= b.len(),
            boundary(a@, p as int), boundary(b@, p as int),
            forall|j: int| 0 <= j < i ==> a[j] == #[trigger] b[j],
        decreases a.len() - i,
    ))]
    while i < a.len() && i < b.len() && a[i] == b[i] {
        i += 1;
        if at_boundary(a, i) && at_boundary(b, i) {
            p = i;
        }
    }

    let mut n = 0usize;
    let mut suffix = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            p + n <= a.len(), p + n <= b.len(), suffix <= n,
            boundary(a@, p as int), boundary(b@, p as int),
            boundary(a@, a.len() - suffix), boundary(b@, b.len() - suffix),
            forall|j: int| 0 <= j < p ==> a[j] == #[trigger] b[j],
            forall|j: int| b.len()-n <= j < b.len() ==> a[a.len()-b.len()+j] == #[trigger] b[j],
        decreases a.len() - n,
    ))]
    while n < a.len() - p && n < b.len() - p && a[a.len() - 1 - n] == b[b.len() - 1 - n] {
        n += 1;
        if at_boundary(a, a.len() - n) && at_boundary(b, b.len() - n) {
            suffix = n;
        }
    }
    let x = a.len() - suffix;
    let y = b.len() - suffix;
    #[cfg(verus_keep_ghost)]
    proof! {
        let out = a@.subrange(0, p as int) + b@.subrange(p as int, y as int)
            + a@.subrange(x as int, a.len() as int);
        assert(out =~= b@) by {
            assert forall|k: int| 0 <= k < b.len() implies #[trigger] out[k] == b@[k] by {
                if k >= y {
                    assert(a@[a.len() - 1 - (b.len() - 1 - k)] == b@[k]);
                }
            }
        }
    }
    (p, x, y)
}
