use crate::{TextBlockPosition, resolve_choice::{Point, Site, accepts, first, point, selected, unique},
    restore_model::Walk, restore_sites::correspond};
use vstd::prelude::*;

verus! {
// Renumbering the nodes leaves every affinity test unchanged, so the first
// accepted site has the same index, including the past-the-end case.
pub(crate) proof fn preserved(
    ids: Walk, a: Seq<Site>, b: Seq<Site>, p: TextBlockPosition, q: TextBlockPosition,
    x: Point, y: Point,
)
    requires
        correspond(ids, a, b), p.offset == q.offset, p.affinity == q.affinity,
        q.block.0 < ids.len(), ids[q.block.0 as int] == p.block,
        selected(p, a, (p.block, 0), x), selected(q, b, (q.block, 0), y),
    ensures y.0.0 < ids.len(), ids[y.0.0 as int] == x.0, x.1 == y.1,
{
    let i = choose|i: int| #[trigger] first(p, a, i) && point(p, a, (p.block, 0), i) == x;
    assert forall|j: int| 0 <= j < i implies !accepts(q, #[trigger] b[j]) by {
        assert(!accepts(p, a[j]));
        assert(a[j].1 == b[j].1 && a[j].2 == b[j].2);
    }
    if i < b.len() {
        assert(accepts(q, b[i]));
        assert(ids[b[i].0.0 as int] == a[i].0);
    } else if b.len() > 0 {
        assert(ids[b[b.len()-1].0.0 as int] == a[a.len()-1].0);
    }
    assert(first(q, b, i));
    let result = point(q, b, (q.block, 0), i);
    assert(selected(q, b, (q.block, 0), result));
    unique(q, b, (q.block, 0), result, y);
}
}
