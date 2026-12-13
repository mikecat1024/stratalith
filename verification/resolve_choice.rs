use crate::{Affinity, NodeId, TextBlockPosition};
use vstd::prelude::*;

verus! {
// A site carries its block-relative start and width. A point carries a local offset.
pub(crate) type Site = (NodeId, nat, nat);
pub(crate) type Point = (NodeId, nat);

pub(crate) open spec fn accepts(p: TextBlockPosition, x: Site) -> bool {
    x.1 <= p.offset && (p.offset < x.1 + x.2
        || (p.offset == x.1 + x.2 && p.affinity == Affinity::Upstream))
}

// The index just beyond the sequence denotes the absence of an accepting site.
pub(crate) open spec fn first(p: TextBlockPosition, xs: Seq<Site>, i: int) -> bool {
    &&& 0 <= i <= xs.len()
    &&& i < xs.len() ==> accepts(p, xs[i])
    &&& forall|j: int| 0 <= j < i ==> !accepts(p, #[trigger] xs[j])
}

pub(crate) open spec fn point(
    p: TextBlockPosition, xs: Seq<Site>, fallback: Point, i: int,
) -> Point {
    if i < xs.len() {
        (xs[i].0, (p.offset - xs[i].1) as nat)
    } else if xs.len() > 0 {
        (xs.last().0, xs.last().2)
    } else {
        fallback
    }
}

pub(crate) open spec fn selected(
    p: TextBlockPosition, xs: Seq<Site>, fallback: Point, r: Point,
) -> bool {
    exists|i: int| #[trigger] first(p, xs, i) && point(p, xs, fallback, i) == r
}

pub(crate) proof fn empty(p: TextBlockPosition, fallback: Point)
    ensures selected(p, seq![], fallback, fallback),
{
    assert(first(p, seq![], 0));
}

pub(crate) proof fn hit(p: TextBlockPosition, x: Site, tail: Seq<Site>, fallback: Point)
    requires accepts(p, x),
    ensures selected(p, seq![x] + tail, fallback, (x.0, (p.offset - x.1) as nat)),
{
    assert(first(p, seq![x] + tail, 0));
}

pub(crate) proof fn miss(
    p: TextBlockPosition, x: Site, tail: Seq<Site>, fallback: Point, r: Point,
)
    requires !accepts(p, x), selected(p, tail, (x.0, x.2), r),
    ensures selected(p, seq![x] + tail, fallback, r),
{
    let xs = seq![x] + tail;
    let i = choose|i: int| #[trigger] first(p, tail, i) && point(p, tail, (x.0, x.2), i) == r;
    assert forall|j: int| 0 <= j < i + 1 implies !accepts(p, #[trigger] xs[j]) by {
        if j > 0 { assert(xs[j] == tail[j-1]); }
    }
    if i < tail.len() {
        assert(xs[i+1] == tail[i]);
    } else if tail.len() > 0 {
        assert(xs.last() == tail.last());
    } else {
        assert(xs.last() == x);
    }
    assert(first(p, xs, i+1));
    assert(point(p, xs, fallback, i+1) == r);
}

pub(crate) proof fn unique(
    p: TextBlockPosition, xs: Seq<Site>, fallback: Point, a: Point, b: Point,
)
    requires selected(p, xs, fallback, a), selected(p, xs, fallback, b),
    ensures a == b,
{
    let i = choose|i: int| #[trigger] first(p, xs, i) && point(p, xs, fallback, i) == a;
    let j = choose|j: int| #[trigger] first(p, xs, j) && point(p, xs, fallback, j) == b;
    if i < j { assert(!accepts(p, xs[i])); }
    if j < i { assert(!accepts(p, xs[j])); }
    assert(i == j);
}
}
