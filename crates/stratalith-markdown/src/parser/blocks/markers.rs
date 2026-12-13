// Block recognizers receive the line after leading indentation is removed.
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(n =>
    ensures
        n <= s.len(),
        forall|i: int| 0 <= i < n ==> #[trigger] s[i] == marker,
        n < s.len() ==> s[n as int] != marker,
))]
pub(super) fn run(s: &[u8], marker: u8) -> usize {
    let mut n = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= s.len(),
            forall|i: int| 0 <= i < n ==> #[trigger] s[i] == marker,
        decreases s.len() - n,
    ))]
    while n < s.len() && s[n] == marker {
        n += 1;
    }
    n
}

#[cfg(verus_keep_ghost)]
verus! {
spec fn count(s: Seq<u8>, n: int, marker: u8) -> int
    decreases n
{
    if n <= 0 { 0 }
    else { count(s, n - 1, marker) + if s[n - 1] == marker { 1int } else { 0 } }
}

pub(super) closed spec fn thematic(s: Seq<u8>) -> bool {
    s.len() > 0 && (s[0] == 45 || s[0] == 42 || s[0] == 95)
        && (forall|i: int| 0 <= i < s.len() ==> #[trigger] s[i] == s[0] || s[i] == 32 || s[i] == 9)
        && count(s, s.len() as int, s[0]) >= 3
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == thematic(s@)))]
pub(super) fn rule(s: &[u8]) -> bool {
    if s.is_empty() {
        return false;
    }
    let marker = s[0];
    if marker != b'-' && marker != b'*' && marker != b'_' {
        return false;
    }
    let mut i = 0usize;
    let mut n = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            s.len() > 0,
            marker == s[0],
            marker == 45 || marker == 42 || marker == 95,
            n <= i <= s.len(),
            n == count(s@, i as int, marker),
            forall|j: int| 0 <= j < i ==> #[trigger] s[j] == marker || s[j] == 32 || s[j] == 9,
        decreases s.len() - i,
    ))]
    while i < s.len() {
        if s[i] == marker {
            n += 1;
        } else if s[i] != b' ' && s[i] != b'\t' {
            return false;
        }
        i += 1;
    }
    n >= 3
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == (indent <= 3 && s.len() >= width &&
        (forall|i: int| 0 <= i < s.len() ==> #[trigger] s[i] == marker)),
))]
pub(super) fn closes(s: &[u8], indent: usize, marker: u8, width: usize) -> bool {
    indent <= 3 && s.len() >= width && run(s, marker) == s.len()
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r.is_some() ==> {
            let n = r.unwrap();
            &&& 1 <= n <= 6
            &&& n <= s.len()
            &&& forall|i: int| 0 <= i < n ==> s[i] == 35
            &&& n == s.len() || s[n as int] == 32 || s[n as int] == 9
        },
        r.is_none() ==> forall|n: int| 1 <= n <= 6 && n <= s.len()
            && (forall|i: int| 0 <= i < n ==> s[i] == 35)
            ==> !(n == s.len() || s[n] == 32 || s[n] == 9),
))]
pub(super) fn atx(s: &[u8]) -> Option<usize> {
    let n = run(s, b'#');
    if n == 0 || n > 6 {
        return None;
    }
    if n < s.len() && s[n] != b' ' && s[n] != b'\t' {
        return None;
    }
    Some(n)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == (width >= 3 && (marker == 126 ||
        (marker == 96 && forall|i: int| 0 <= i < info.len() ==> info[i] != 96))),
))]
pub(super) fn opens(marker: u8, width: usize, info: &[u8]) -> bool {
    if width < 3 {
        return false;
    }
    if marker == b'~' {
        return true;
    }
    if marker != b'`' {
        return false;
    }
    let mut i = 0usize;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= info.len(),
            marker == 96, width >= 3,
            forall|j: int| 0 <= j < i ==> info[j] != 96,
        decreases info.len() - i,
    ))]
    while i < info.len() {
        if info[i] == b'`' {
            return false;
        }
        i += 1;
    }
    true
}

#[cfg(verus_keep_ghost)]
verus! {
pub(super) closed spec fn decimal(s: Seq<u8>, n: int) -> int
    decreases n
{
    if n <= 0 { 0 } else { decimal(s, n-1) * 10 + s[n-1] - 48 }
}

spec fn limit(n: int) -> int {
    if n == 0 { 1 } else if n == 1 { 10 } else if n == 2 { 100 }
    else if n == 3 { 1000 } else if n == 4 { 10000 } else if n == 5 { 100000 }
    else if n == 6 { 1000000 } else if n == 7 { 10000000 }
    else if n == 8 { 100000000 } else { 1000000000 }
}

pub(super) closed spec fn list_prefix(s: Seq<u8>, n: int) -> bool {
    &&& 0 <= n <= 9 && n < s.len()
    &&& forall|j: int| 0 <= j < n ==> 48 <= #[trigger] s[j] <= 57
    &&& if n == 0 { s[n] == 42 || s[n] == 43 || s[n] == 45 }
        else { s[n] == 41 || s[n] == 46 }
}
}

// CommonMark §5.2. Stop at the tenth digit even for very long input.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r.is_some() ==> {
            let (n, value) = r.unwrap();
            &&& list_prefix(s@, n as int)
            &&& value == decimal(s@, n as int)
            &&& value < 1000000000
        },
        r.is_none() ==> forall|n: int| !list_prefix(s@, n),
))]
pub(super) fn list(s: &[u8]) -> Option<(usize, u32)> {
    let mut i = 0usize;
    let mut value = 0u32;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= s.len(), i <= 9,
            value == decimal(s@, i as int),
            value < limit(i as int),
            forall|j: int| 0 <= j < i ==> 48 <= #[trigger] s[j] <= 57,
        decreases s.len() - i,
    ))]
    while i < s.len() {
        let b = s[i];
        if b < b'0' || b > b'9' {
            let valid = if i == 0 {
                b == b'*' || b == b'+' || b == b'-'
            } else {
                b == b'.' || b == b')'
            };
            return if valid { Some((i, value)) } else { None };
        }
        if i == 9 {
            return None;
        }
        value = value * 10 + u32::from(b - b'0');
        i += 1;
    }
    None
}
