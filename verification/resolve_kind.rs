use crate::{
    Document, NodeId, TextBlockPosition,
    cursor::{atomic, node_width, pending_width, subtree_width},
    resolve_choice::{Point, first, point}, resolve_lookup::Tree,
    resolve_scan::{correct, projection, sites}, traversal::advance,
};
use vstd::prelude::*;

verus! {
proof fn projected(m: Tree, stack: Seq<NodeId>, n: nat, base: nat)
    ensures ({
        let xs = sites(m, stack, n, base);
        &&& xs.len() == 0 ==> pending_width(m, stack, n) == 0
        &&& forall|i: int| 0 <= i < xs.len() ==> atomic(m[(#[trigger] xs[i]).0.0].kind)
    }),
    decreases n,
{
    if n == 0 || stack.len() == 0 { return; }
    let id = stack.last();
    let kind = m[id.0].kind;
    let width = node_width(kind);
    let next = advance(m, stack, !atomic(kind));
    let xs = sites(m, stack, n, base);
    let tail = sites(m, next, (n-1) as nat, base+width);
    projected(m, next, (n-1) as nat, base+width);
    if atomic(kind) {
        assert(xs == seq![(id, base, width)] + tail);
        assert forall|i: int| 0 <= i < xs.len() implies atomic(m[(#[trigger] xs[i]).0.0].kind) by {
            if i == 0 { assert(xs[i].0 == id); }
            else { assert(xs[i] == tail[i-1]); }
        }
    } else {
        assert(width == 0 && xs == tail);
    }
}

// A container can be the resolved node only when there are no cursor sites.
// Empty text leaves still count as sites, even though they have zero width.
pub(crate) proof fn shape(doc: Document, p: TextBlockPosition, q: Point)
    requires correct(doc, p, q),
    ensures
        q.0 == p.block && !atomic(doc.arena.nodes@[q.0.0].kind)
            ==> subtree_width(doc.arena.nodes@, p.block) == 0,
        !atomic(doc.arena.nodes@[q.0.0].kind) ==> q.0 == p.block,
{
    let m = doc.arena.nodes@;
    let xs = projection(doc, p.block);
    projected(m, seq![p.block], m.dom().len(), 0);
    let i = choose|i: int| #[trigger] first(p, xs, i) && point(p, xs, (p.block, 0), i) == q;
    if i < xs.len() {
        assert(atomic(m[xs[i].0.0].kind));
    } else if xs.len() > 0 {
        assert(atomic(m[xs[xs.len()-1].0.0].kind));
    } else {
        assert(q.0 == p.block);
    }
}
}
