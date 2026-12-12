#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

// CommonMark 0.31.2 §6.2, rules 9 and 10. Reduce before adding so even
// independent machine-sized run lengths cannot overflow.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == (same_mark && (!dual || (a + b) % 3 != 0 || (a % 3 == 0 && b % 3 == 0))),
))]
pub(super) fn compatible(same_mark: bool, dual: bool, a: usize, b: usize) -> bool {
    same_mark && (!dual || a % 3 == 0 || a % 3 + b % 3 != 3)
}

// Classify one direction, swapping the neighbors for closing runs.
// A missing neighbor counts as whitespace.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r == (!inner_space && (!inner_punct || outer_space || outer_punct)
        && (star || outer_space || outer_punct)),
))]
pub(super) fn can_start(
    star: bool,
    inner_space: bool,
    inner_punct: bool,
    outer_space: bool,
    outer_punct: bool,
) -> bool {
    let left = !inner_space && (!inner_punct || outer_space || outer_punct);
    let right = !outer_space && (!outer_punct || inner_space || inner_punct);
    left && (star || !right || outer_punct)
}

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
pub(super) struct Run {
    pub mark: char,
    pub width: usize,
    pub opens: bool,
    pub closes: bool,
}

// Keep the original width for the rule of three even after partial consumption.
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
pub(super) struct Opener<T> {
    pub run: Run,
    pub outer_depth: usize,
    pub remaining: usize,
    pub before: T,
}

#[cfg(verus_keep_ghost)]
verus! {
pub(super) closed spec fn pair(a: Run, b: Run) -> bool {
    &&& a.mark == b.mark
    &&& !(a.closes || b.opens) || (a.width + b.width) % 3 != 0
        || (a.width % 3 == 0 && b.width % 3 == 0)
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r.is_some() ==> {
            let i = r.unwrap() as int;
            &&& i < stack.len()
            &&& pair(stack[i].run, *closer)
            &&& forall|j: int| i < j < stack.len() ==> !pair(#[trigger] stack[j].run, *closer)
        },
        r.is_none() ==> forall|j: int| 0 <= j < stack.len() ==> !pair(#[trigger] stack[j].run, *closer),
))]
pub(super) fn nearest<T>(stack: &[Opener<T>], closer: &Run) -> Option<usize> {
    let mut i = stack.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= stack.len(),
            forall|j: int| i <= j < stack.len() ==> !pair(#[trigger] stack[j].run, *closer),
        decreases i,
    ))]
    while i > 0 {
        i -= 1;
        let run = &stack[i].run;
        if compatible(
            run.mark == closer.mark,
            run.closes || closer.opens,
            run.width,
            closer.width,
        ) {
            return Some(i);
        }
    }
    None
}

#[cfg_attr(verus_keep_ghost, verus_spec(n =>
    requires *old(left) > 0, *old(right) > 0,
    ensures
        n == (if *old(left) >= 2 && *old(right) >= 2 { 2usize } else { 1usize }),
        *final(left) + n == *old(left),
        *final(right) + n == *old(right),
        *final(left) < *old(left), *final(right) < *old(right),
))]
pub(super) fn consume(left: &mut usize, right: &mut usize) -> usize {
    let n = (*left).min(*right).min(2);
    *left -= n;
    *right -= n;
    n
}
