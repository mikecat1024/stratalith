use crate::{OperationId, builtin};
#[path = "../crates/stratalith-core/src/collaboration/tree/ancestry.rs"]
mod ancestry;
#[path = "../crates/stratalith-core/src/collaboration/tree/child_order.rs"]
mod child_order;
#[path = "../crates/stratalith-core/src/collaboration/tree/layout.rs"]
mod layout;
#[path = "../crates/stratalith-core/src/collaboration/tree/pending.rs"]
mod pending;
#[path = "../crates/stratalith-core/src/collaboration/tree/frontier.rs"]
mod frontier;
#[path = "../crates/stratalith-core/src/collaboration/tree/caret_repair.rs"]
mod caret_repair;
#[path = "../crates/stratalith-core/src/collaboration/tree/walk.rs"]
pub(crate) mod walk;
#[path = "walk_unique.rs"]
mod walk_unique;
#[path = "accepted_sites.rs"]
pub(crate) mod accepted_sites;

use crate::builtin::{FIRST_TEXT, ROOT_PARAGRAPH};
use layout::Layout;
use vstd::prelude::*;
use walk::Site;

verus! {
// One entry per Place in replay order, with its undo decision. The
// operation log and the other patch variants are upstream of this trace.
pub(crate) type Move = (OperationId, Option<OperationId>, Option<OperationId>, bool);
type Revision = (Layout, bool);

spec fn initial(l: Layout) -> bool {
    &&& l.links() == Map::empty().insert(ROOT_PARAGRAPH, None)
        .insert(FIRST_TEXT, Some(ROOT_PARAGRAPH))
    &&& l.list(None) == seq![ROOT_PARAGRAPH] && l.list(Some(ROOT_PARAGRAPH)) == seq![FIRST_TEXT]
}

spec fn follows(a: Revision, b: Revision, op: Move) -> bool {
    a.0.transition(&b.0, op.0, op.1, op.2, op.3, b.1)
}

pub(crate) closed spec fn prefix(ops: Seq<Move>, h: Seq<Revision>, n: int) -> bool {
    &&& 0 <= n <= ops.len() && h.len() == n + 1
    &&& initial(h[0].0)
    &&& forall|i: int| 0 <= i <= n ==> (#[trigger] h[i]).0.valid()
    &&& forall|i: int| 0 <= i < n ==> follows(h[i], h[i+1], #[trigger] ops[i])
}

#[verifier::prophetic]
pub(crate) open spec fn generated<F: Fn(Site) -> Option<bool>>(
    ops: Seq<Move>, accept: F, xs: Seq<Site>, repaired: bool,
) -> bool {
    &&& walk::ordered(xs)
    &&& exists|h: Seq<Revision>| #[trigger] prefix(ops, h, ops.len() as int)
        && walk::projected(&h.last().0, accept, xs, repaired)
}

proof fn advance(ops: Seq<Move>, h: Seq<Revision>, n: int, rev: Revision)
    requires prefix(ops, h, n), n < ops.len(), rev.0.valid(), follows(h.last(), rev, ops[n]),
    ensures prefix(ops, h.push(rev), n+1),
{
    let more = h.push(rev);
    assert forall|i: int| 0 <= i <= n+1 implies (#[trigger] more[i]).0.valid() by {
        if i <= n { assert(more[i] == h[i]); }
    }
    assert forall|i: int| 0 <= i < n+1 implies follows(more[i], more[i+1], #[trigger] ops[i]) by {
        if i < n { assert(more[i+1] == h[i+1]); }
    }
}

pub(crate) fn replay<F: Fn(Site) -> Option<bool>>(
    ops: &[Move], accept: F,
) -> (r: (Vec<Site>, bool))
    requires forall|s: Site| #[trigger] accept.requires((s,)),
    ensures generated(ops@, accept, r.0@, r.1),
{
    let mut l = Layout::seeded();
    let ghost mut h = seq![(l, true)];
    let mut i = 0;
    while i < ops.len()
        invariant
            i <= ops.len(), prefix(ops@, h, i as int), l == h.last().0, l.valid(),
        decreases ops.len() - i,
    {
        let (node, parent, after, active) = ops[i];
        let accepted = l.place(node, parent, after, active);
        proof {
            advance(ops@, h, i as int, (l, accepted));
            h = h.push((l, accepted));
        }
        i += 1;
    }
    walk::visible(&l, accept)
}
}

verus! {
spec fn same(a: Layout, b: Layout) -> bool {
    &&& a.links() == b.links()
    &&& forall|p| #[trigger] a.list(p) == b.list(p)
}

proof fn no_child(l: Layout, p: Option<OperationId>)
    requires initial(l), l.valid(), p != None, p != Some(ROOT_PARAGRAPH),
    ensures l.list(p) == seq![],
{
    if l.list(p).len() > 0 {
        let x = l.list(p)[0];
        assert(l.list(p).contains(x));
        assert(l.links().contains_key(x) && l.links()[x] == p);
    }
    assert(l.list(p) =~= seq![]);
}

proof fn agree_step(a: Revision, b: Revision, x: Revision, y: Revision, op: Move)
    requires same(a.0, b.0), follows(a, x, op), follows(b, y, op),
    ensures x.1 == y.1, same(x.0, y.0),
{
    assert(x.1 == y.1);
    if x.1 {
        assert forall|p| #[trigger] x.0.list(p) == y.0.list(p) by {
            assert(a.0.list(p) == b.0.list(p));
            assert(a.0.without(p, op.0) == b.0.without(p, op.0));
            if p == op.1 {
                let base = a.0.without(p, op.0);
                assert(x.0.list(p) == base.insert(child_order::position(base, op.2), op.0));
            }
        }
    }
}

proof fn agree(ops: Seq<Move>, a: Seq<Revision>, b: Seq<Revision>, i: int)
    requires prefix(ops, a, ops.len() as int), prefix(ops, b, ops.len() as int),
        0 <= i <= ops.len(),
    ensures same(a[i].0, b[i].0), i > 0 ==> a[i].1 == b[i].1,
    decreases i,
{
    if i == 0 {
        assert forall|p| #[trigger] a[0].0.list(p) == b[0].0.list(p) by {
            if p != None && p != Some(ROOT_PARAGRAPH) {
                no_child(a[0].0, p);
                no_child(b[0].0, p);
            }
        }
    } else {
        agree(ops, a, b, i-1);
        agree_step(a[i-1], b[i-1], a[i], b[i], ops[i-1]);
    }
}
}

verus! {
// The two histories can use different map storage. Only the placements,
// including the activity flags, and the visibility decisions must agree.
pub(crate) proof fn deterministic<F: Fn(Site) -> Option<bool>>(
    ops: Seq<Move>, f: F, x: Seq<Site>, a: bool, y: Seq<Site>, b: bool,
)
    requires walk_unique::single(f), generated(ops, f, x, a), generated(ops, f, y, b),
    ensures x == y, a == b,
{
    let u = choose|h: Seq<Revision>| #[trigger] prefix(ops, h, ops.len() as int)
        && walk::projected(&h.last().0, f, x, a);
    let v = choose|h: Seq<Revision>| #[trigger] prefix(ops, h, ops.len() as int)
        && walk::projected(&h.last().0, f, y, b);
    agree(ops, u, v, ops.len() as int);
    walk_unique::unique(&u.last().0, &v.last().0, f, x, a, y, b);
}
}
