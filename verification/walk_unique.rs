use super::{
    OperationId, builtin::CARET_PARAGRAPH, caret_repair, layout::Layout, pending::appended,
    walk::{Frame, Site, projected, step, trace},
};
use vstd::prelude::*;

verus! {
#[verifier::prophetic]
pub(crate) open spec fn single<F: Fn(Site) -> Option<bool>>(f: F) -> bool {
    forall|s: Site, a: Option<bool>, b: Option<bool>|
        #[trigger] f.ensures((s,), a) && #[trigger] f.ensures((s,), b) ==> a == b
}

proof fn stack(
    before: Seq<Site>, x: Seq<Site>, y: Seq<Site>, children: Seq<OperationId>,
    parent: Option<OperationId>,
)
    requires appended(before, x, children, parent), appended(before, y, children, parent),
    ensures x == y,
{
    assert(x =~= y);
}

proof fn next<F: Fn(Site) -> Option<bool>>(
    l: &Layout, second: &Layout, f: F, start: Frame, x: Frame, y: Frame,
)
    requires single(f), step(l, f, start, x), step(second, f, start, y),
        forall|p| #[trigger] l.list(p) == second.list(p),
    ensures x == y,
{
    let s = start.0.last();
    if f.ensures((s,), None) {
        assert forall|v: bool| !#[trigger] f.ensures((s,), Some(v)) by {}
    } else {
        let a = choose|v: bool| #[trigger] f.ensures((s,), Some(v)) && x.2 == (start.2 || v);
        let b = choose|v: bool| #[trigger] f.ensures((s,), Some(v)) && y.2 == (start.2 || v);
        assert(a == b);
        let parent = Some(s.0);
        stack(start.0.drop_last(), x.0, y.0, l.list(parent), parent);
    }
}

// Equal root and child lists fix each stack, including the order of
// siblings left pending while the walk processes a subtree.
proof fn frame<F: Fn(Site) -> Option<bool>>(
    l: &Layout, second: &Layout, f: F, x: Seq<Frame>, y: Seq<Frame>, i: int,
)
    requires single(f), trace(l, f, x), trace(second, f, y),
        forall|p| #[trigger] l.list(p) == second.list(p),
        0 <= i < x.len(), i < y.len(),
    ensures x[i] == y[i],
    decreases i,
{
    if i == 0 {
        stack(seq![], x[0].0, y[0].0, l.list(None), None);
    } else {
        frame(l, second, f, x, y, i-1);
        next(l, second, f, x[i-1], x[i], y[i]);
    }
}

#[verifier::prophetic]
spec fn witness<F: Fn(Site) -> Option<bool>>(
    l: &Layout, f: F, xs: Seq<Site>, repaired: bool,
) -> Seq<Frame>
    recommends projected(l, f, xs, repaired),
{
    choose|frames: Seq<Frame>| {
        let last = frames.last();
        &&& #[trigger] trace(l, f, frames)
        &&& last.0.len() == 0 && repaired == !last.2
        &&& xs == if repaired { caret_repair::repaired(last.1, CARET_PARAGRAPH) } else { last.1 }
    }
}

pub(crate) proof fn unique<F: Fn(Site) -> Option<bool>>(
    l: &Layout, second: &Layout, f: F, x: Seq<Site>, a: bool, y: Seq<Site>, b: bool,
)
    requires single(f), forall|p| #[trigger] l.list(p) == second.list(p),
        projected(l, f, x, a), projected(second, f, y, b),
    ensures x == y, a == b,
{
    let u = witness(l, f, x, a);
    let v = witness(second, f, y, b);
    let i = if u.len() <= v.len() { u.len()-1 } else { v.len()-1 };
    frame(l, second, f, u, v, i);
    // Neither trace can step beyond the other's empty stack.
    if i+1 < u.len() { assert(step(l, f, u[i], u[i+1])); }
    if i+1 < v.len() { assert(step(second, f, v[i], v[i+1])); }
    assert(u.last() == v.last());
}
}
