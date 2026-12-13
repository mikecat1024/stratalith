// CommonMark §§2.1, 2.3. A CRLF contributes exactly one line ending.
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, std_specs::iter::IteratorSpec};

#[cfg(verus_keep_ghost)]
verus! {
pub(super) closed spec fn normalized(s: Seq<char>, n: int) -> Seq<char>
    decreases n
{
    if n <= 0 { Seq::empty() }
    else {
        let prev = normalized(s, n-1);
        match s[n-1] {
            '\n' if n >= 2 && s[n-2] == '\r' => prev,
            '\r' => prev.push('\n'),
            '\0' => prev.push('�'),
            c => prev.push(c),
        }
    }
}
}

// Keep ordinary Markdown borrowed without constructing an output buffer.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures !r ==> normalized(s@, s@.len() as int) == s@,
))]
fn needs_normalization(s: &str) -> bool {
    let mut chars = s.chars();
    #[cfg(verus_keep_ghost)]
    #[verifier::spec]
    let mut i: int;
    #[cfg(verus_keep_ghost)]
    proof! { i = 0; }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= s@.len(),
            chars.remaining() == s@.skip(i),
            i > 0 ==> s@[i-1] != '\r',
            normalized(s@, i) == s@.take(i),
        decreases chars.remaining().len(),
    ))]
    loop {
        let Some(c) = chars.next() else {
            return false;
        };
        if c == '\r' || c == '\0' {
            return true;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(s@.take(i).push(c) =~= s@.take(i+1));
            i = i + 1;
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r.is_none() ==> normalized(s@, s@.len() as int) == s@,
        r.is_some() ==> r.unwrap()@ == normalized(s@, s@.len() as int),
))]
pub(super) fn normalize(s: &str) -> Option<String> {
    if !needs_normalization(s) {
        return None;
    }
    let mut chars = s.chars();
    let mut out = String::new();
    let mut cr = false;
    #[cfg(verus_keep_ghost)]
    #[verifier::spec]
    let mut i: int;
    #[cfg(verus_keep_ghost)]
    proof! { i = 0; }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= i <= s@.len(),
            chars.remaining() == s@.skip(i),
            cr == (i > 0 && s@[i-1] == '\r'),
            out@ == normalized(s@, i),
        decreases chars.remaining().len(),
    ))]
    loop {
        let Some(c) = chars.next() else {
            return Some(out);
        };
        match c {
            '\r' => {
                out.push('\n');
            }
            '\0' => {
                out.push('�');
            }
            '\n' if cr => {}
            _ => out.push(c),
        }
        cr = c == '\r';
        #[cfg(verus_keep_ghost)]
        proof! { i = i + 1; }
    }
}
