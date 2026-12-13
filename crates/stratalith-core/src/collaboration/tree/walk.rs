//! Depth-first projection of the reachable placements. Rejecting a site
//! skips the subtree, including all its otherwise-visible descendants.
use super::{OperationId, builtin::CARET_PARAGRAPH, caret_repair, layout::Layout, pending};
#[cfg(verus_keep_ghost)]
use super::frontier;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

pub(crate) type Site = (OperationId, Option<OperationId>);

#[cfg(verus_keep_ghost)]
verus! {
pub(crate) open spec fn keys(xs: Seq<Site>) -> Seq<OperationId> {
    xs.map_values(|s: Site| s.0)
}

pub(crate) open spec fn ordered(xs: Seq<Site>) -> bool {
    &&& keys(xs).no_duplicates()
    &&& forall|i: int| 0 <= i < xs.len() && (#[trigger] xs[i]).1.is_some() ==>
        exists|j: int| 0 <= j < i && (#[trigger] xs[j]).0 == xs[i].1.unwrap()
}

// Each frame records the remaining stack, the accepted prefix, and whether
// that prefix contains a text block. The callback supplies both decisions.
pub(crate) type Frame = (Seq<Site>, Seq<Site>, bool);

pub(crate) open spec fn advance(
    layout: &Layout, a: Frame, b: Frame, skip: bool, show: bool,
) -> bool {
    let s = a.0.last();
    let rest = a.0.drop_last();
    &&& a.0.len() > 0
    &&& (skip && b == (rest, a.1, a.2)) || (
        show && b.1 == a.1.push(s)
        && pending::appended(rest, b.0, layout.list(Some(s.0)), Some(s.0))
    )
}

#[verifier::prophetic]
pub(crate) open spec fn step<F: Fn(Site) -> Option<bool>>(
    layout: &Layout, accept: F, a: Frame, b: Frame,
) -> bool {
    let s = a.0.last();
    advance(layout, a, b, accept.ensures((s,), None),
        exists|text: bool| #[trigger] accept.ensures((s,), Some(text)) && b.2 == (a.2 || text))
}

#[verifier::prophetic]
pub(crate) open spec fn trace<F: Fn(Site) -> Option<bool>>(
    layout: &Layout, accept: F, frames: Seq<Frame>,
) -> bool {
    &&& frames.len() > 0
    &&& pending::appended(seq![], frames[0].0, layout.list(None), None)
    &&& frames[0].1 == seq![] && !frames[0].2
    &&& forall|i: int| 1 <= i < frames.len() ==>
        step(layout, accept, frames[i-1], #[trigger] frames[i])
}

#[verifier::prophetic]
pub(crate) open spec fn projected<F: Fn(Site) -> Option<bool>>(
    layout: &Layout, accept: F, xs: Seq<Site>, repaired: bool,
) -> bool {
    exists|frames: Seq<Frame>| {
        let last = frames.last();
        &&& #[trigger] trace(layout, accept, frames)
        &&& last.0.len() == 0 && repaired == !last.2
        &&& xs == if repaired { caret_repair::repaired(last.1, CARET_PARAGRAPH) } else { last.1 }
    }
}

proof fn extend<F: Fn(Site) -> Option<bool>>(
    l: &Layout, accept: F, h: Seq<Frame>, next: Frame,
)
    requires trace(l, accept, h), step(l, accept, h.last(), next),
    ensures trace(l, accept, h.push(next)),
{
    let more = h.push(next);
    assert forall|i: int| 1 <= i < more.len() implies
        step(l, accept, more[i-1], #[trigger] more[i]) by {
        if i < h.len() { assert(more[i] == h[i]); }
    }
}
}

// None prunes a subtree. A visible site reports whether it can host a caret.
// The flag in the result tells the caller to restore the reserved kind.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires layout.valid(), forall|s: Site| #[trigger] accept.requires((s,)),
    ensures ordered(r.0@), projected(layout, accept, r.0@, r.1),
))]
pub(super) fn visible<F: Fn(Site) -> Option<bool>>(
    layout: &Layout, accept: F,
) -> (Vec<Site>, bool) {
    let mut stack = Vec::new();
    pending::push_children(&mut stack, layout.children(None), None);
    let mut visible = Vec::new();
    let mut has_text_block = false;
    #[cfg(verus_keep_ghost)]
    proof! { frontier::start(layout, stack@); }
    #[cfg(verus_keep_ghost)]
    proof_decl! { let ghost mut h = seq![(stack@, visible@, false)]; }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            layout.valid(), forall|s: Site| #[trigger] accept.requires((s,)),
            frontier::ready(layout, visible@, stack@),
            trace(layout, accept, h), h.last() == (stack@, visible@, has_text_block),
        decreases frontier::remaining(layout, visible@), stack.len(),
    ))]
    while !stack.is_empty() {
        let site = stack.pop().unwrap();
        if let Some(text) = accept(site) {
            has_text_block |= text;
            visible.push(site);
            let parent = Some(site.0);
            pending::push_children(&mut stack, layout.children(parent), parent);
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(accept.ensures((site,), Some(text)));
                frontier::descend(layout, h.last().1, h.last().0, stack@);
            }
        } else {
            #[cfg(verus_keep_ghost)]
            proof! { frontier::skip(layout, visible@, h.last().0); }
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            let next = (stack@, visible@, has_text_block);
            extend(layout, accept, h, next);
            h = h.push(next);
        }
    }
    if !has_text_block {
        caret_repair::repair(&mut visible, CARET_PARAGRAPH);
    }
    (visible, !has_text_block)
}
