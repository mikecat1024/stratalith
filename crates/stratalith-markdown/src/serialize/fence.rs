#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {
// Number of consecutive marker bytes immediately before boundary end.
pub(super) closed spec fn suffix(s: Seq<u8>, marker: u8, end: int) -> int
    decreases end
{
    if end > 0 && s[end - 1] == marker { 1 + suffix(s, marker, end - 1) }
    else { 0 }
}
}

// Choose the shortest allowed fence longer than every run in the body.
#[cfg_attr(verus_keep_ghost, verus_spec(width =>
    requires s.len() < usize::MAX, minimum > 0,
    ensures
        width >= minimum,
        forall|end: int| 0 <= end <= s.len() ==> suffix(s@, marker, end) < width,
        width > minimum ==> exists|end: int| 0 <= end <= s.len() && suffix(s@, marker, end) + 1 == width,
))]
pub(super) fn fence_width(s: &[u8], marker: u8, minimum: usize) -> usize {
    let mut i = 0usize;
    let mut current = 0usize;
    let mut width = minimum;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= s.len() < usize::MAX,
            width >= minimum > 0,
            current <= i,
            current == suffix(s@, marker, i as int),
            forall|end: int| 0 <= end <= i ==> suffix(s@, marker, end) < width,
            width > minimum ==> exists|end: int| 0 <= end <= i && suffix(s@, marker, end) + 1 == width,
        decreases s.len() - i,
    ))]
    while i < s.len() {
        current = if s[i] == marker { current + 1 } else { 0 };
        width = width.max(current + 1);
        i += 1;
    }
    width
}
