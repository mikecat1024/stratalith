use super::{
    Move, Revision, builtin::CARET_PARAGRAPH, caret_repair::{in_subtree, repaired, survivors},
    generated, layout::Layout, prefix, walk::{Frame, Site, projected, step, trace},
};
use vstd::prelude::*;

verus! {
#[verifier::prophetic]
pub(crate) open spec fn accepted<F: Fn(Site) -> Option<bool>>(accept: F, s: Site) -> bool {
    exists|b: bool| #[trigger] accept.ensures((s,), Some(b))
}

// The text flag starts clear and can only be set by an accepted site.
proof fn frame<F: Fn(Site) -> Option<bool>>(
    l: &Layout, accept: F, h: Seq<Frame>, i: int,
)
    requires trace(l, accept, h), 0 <= i < h.len(),
    ensures h[i].2 ==> h[i].1.len() > 0,
        forall|j: int| 0 <= j < h[i].1.len() ==> accepted(accept, #[trigger] h[i].1[j]),
    decreases i,
{
    if i == 0 { return; }
    frame(l, accept, h, i-1);
    let a = h[i-1];
    let b = h[i];
    assert(step(l, accept, a, b));
    if b.1 == a.1 {
        assert(b.2 == a.2);
        return;
    }
    let s = a.0.last();
    let text = choose|t: bool| #[trigger] accept.ensures((s,), Some(t)) && b.2 == (a.2 || t);
    assert(accepted(accept, s));
    assert(b.1 == a.1.push(s));
    assert forall|j: int| 0 <= j < b.1.len() implies accepted(accept, #[trigger] b.1[j]) by {
        if j < a.1.len() { assert(b.1[j] == a.1[j]); }
        else { assert(b.1[j] == s); }
    }
}

// Repair removes entire subtrees. Surviving entries retain both their
// original key and their parent, which together form the callback argument.
proof fn source(xs: Seq<Site>, n: int, i: int) -> (j: int)
    requires 0 <= n <= xs.len(), 0 <= i < survivors(xs, CARET_PARAGRAPH, n).len(),
    ensures 0 <= j < n, xs[j] == survivors(xs, CARET_PARAGRAPH, n)[i],
    decreases n,
{
    assert(n > 0);
    let before = survivors(xs, CARET_PARAGRAPH, n-1);
    let after = survivors(xs, CARET_PARAGRAPH, n);
    if i < before.len() {
        assert(after[i] == before[i]);
        source(xs, n-1, i)
    } else {
        assert(!in_subtree(xs, CARET_PARAGRAPH, n-1));
        assert(after == before.push(xs[n-1]));
        n-1
    }
}

// A nonempty unmodified traversal ends at a frame with a text block.
// The repair path always appends the caret after all surviving sites.
#[verifier::spinoff_prover]
proof fn finish<F: Fn(Site) -> Option<bool>>(
    accept: F, xs: Seq<Site>, sites: Seq<Site>, flag: bool,
)
    requires
        !flag ==> xs.len() > 0,
        forall|i: int| 0 <= i < xs.len() ==> accepted(accept, #[trigger] xs[i]),
        sites == if flag { repaired(xs, CARET_PARAGRAPH) } else { xs },
    ensures sites.len() > 0, flag ==> sites.last() == (CARET_PARAGRAPH, None),
        forall|i: int| #![trigger sites[i]] 0 <= i < sites.len() ==>
            (flag && i == sites.len()-1 && sites[i] == (CARET_PARAGRAPH, None))
            || accepted(accept, sites[i]),
{
    let kept = survivors(xs, CARET_PARAGRAPH, xs.len() as int);
    if flag {
        assert(sites == kept.push((CARET_PARAGRAPH, None)));
        assert(sites[kept.len() as int] == (CARET_PARAGRAPH, None));
    }
    assert forall|i: int| #![trigger sites[i]] 0 <= i < sites.len() implies
        (flag && i == sites.len()-1 && sites[i] == (CARET_PARAGRAPH, None))
        || accepted(accept, sites[i]) by {
        if !flag {
            assert(accepted(accept, xs[i]));
        } else if i < kept.len() {
            let j = source(xs, xs.len() as int, i);
            assert(sites[i] == kept[i]);
            assert(accepted(accept, xs[j]));
        }
    }
}

#[verifier::spinoff_prover]
pub(crate) proof fn covered<F: Fn(Site) -> Option<bool>>(
    ops: Seq<Move>, accept: F, sites: Seq<Site>, flag: bool,
)
    requires generated(ops, accept, sites, flag),
    ensures sites.len() > 0, flag ==> sites.last() == (CARET_PARAGRAPH, None),
        forall|i: int| #![trigger sites[i]] 0 <= i < sites.len() ==>
            (flag && i == sites.len()-1 && sites[i] == (CARET_PARAGRAPH, None))
            || accepted(accept, sites[i]),
{
    let h = choose|h: Seq<Revision>| #[trigger] prefix(ops, h, ops.len() as int)
        && projected(&h.last().0, accept, sites, flag);
    let l = &h.last().0;
    let frames = choose|frames: Seq<Frame>| {
        let last = frames.last();
        &&& #[trigger] trace(l, accept, frames)
        &&& last.0.len() == 0 && flag == !last.2
        &&& sites == if flag { repaired(last.1, CARET_PARAGRAPH) } else { last.1 }
    };
    frame(l, accept, frames, frames.len()-1);
    assert(frames.last() == frames[frames.len()-1]);
    let xs = frames.last().1;
    finish(accept, xs, sites, flag);
}

pub(crate) proof fn none<F: Fn(Site) -> Option<bool>>(
    ops: Seq<Move>, accept: F, sites: Seq<Site>, flag: bool,
)
    requires generated(ops, accept, sites, flag),
        forall|s: Site, b: bool| !#[trigger] accept.ensures((s,), Some(b)),
    ensures flag, sites == seq![(CARET_PARAGRAPH, None)],
{
    covered(ops, accept, sites, flag);
    assert(!accepted(accept, sites[0]));
    assert(flag && sites.len() == 1 && sites[0] == (CARET_PARAGRAPH, None));
    assert(sites =~= seq![(CARET_PARAGRAPH, None)]);
}
}
