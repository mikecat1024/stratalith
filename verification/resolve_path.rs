use crate::ancestor::{is_block, nearest};
use crate::cursor::atomic;
use crate::forest::{children, edge, forest};
use crate::kind::{accepts_child, block_kind};
use crate::placement_invariant::allowed;
use crate::wrap::sound;
use crate::wrapping::content;
use crate::{Document, NodeId, traversal};
use vstd::prelude::*;

verus! {
pub(crate) open spec fn belongs(doc: Document, root: NodeId, pending: Seq<NodeId>) -> bool {
    let m = doc.arena.nodes@;
    forall|x: NodeId| #[trigger] pending.contains(x) ==> {
        &&& m.contains_key(x.0)
        &&& forall|d: Map<u64, nat>| #[trigger] forest(m, d) ==> nearest(m, d, x) == Some(root)
    }
}

pub(crate) proof fn start(doc: Document, root: NodeId)
    requires sound(doc), doc.arena.nodes@.contains_key(root.0),
        is_block(doc.arena.nodes@[root.0].kind),
    ensures belongs(doc, root, seq![root]),
{
    let m = doc.arena.nodes@;
    assert forall|d: Map<u64, nat>| #[trigger] forest(m, d) implies nearest(m, d, root) == Some(root) by {}
    assert forall|x: NodeId| #[trigger] seq![root].contains(x) implies x == root by {}
}

// Only inline nodes can occur below a text block, even through nested containers.
proof fn inside(doc: Document, d: Map<u64, nat>, x: NodeId)
    requires sound(doc), forest(doc.arena.nodes@, d), doc.arena.nodes@.contains_key(x.0),
        nearest(doc.arena.nodes@, d, x).is_some(),
    ensures content(doc.arena.nodes@[x.0].kind),
    decreases d[x.0],
{
    let m = doc.arena.nodes@;
    let k = m[x.0].kind;
    if !is_block(k) {
        let p = m[x.0].parent.unwrap();
        assert(m[x.0].parent == Some(p));
        assert(edge(m, p.0, x, d));
        assert(nearest(m, d, x) == nearest(m, d, p));
        inside(doc, d, p);
        assert(allowed(m, d, Some(p), k));
        assert(accepts_child(m[p.0].kind, k));
        assert(!block_kind(k));
    }
}

pub(crate) proof fn advance(doc: Document, root: NodeId, pending: Seq<NodeId>)
    requires
        sound(doc), belongs(doc, root, pending), pending.len() > 0,
        doc.arena.nodes@.contains_key(root.0), is_block(doc.arena.nodes@[root.0].kind),
    ensures
        belongs(doc, root, traversal::advance(doc.arena.nodes@, pending,
            !atomic(doc.arena.nodes@[pending.last().0].kind))),
        doc.arena.nodes@.contains_key(pending.last().0),
        forall|d: Map<u64, nat>| #[trigger] forest(doc.arena.nodes@, d)
            ==> nearest(doc.arena.nodes@, d, pending.last()) == Some(root),
{
    let m = doc.arena.nodes@;
    let p = pending.last();
    let next = traversal::advance(m, pending, !atomic(m[p.0].kind));
    assert(pending.contains(p));
    let rank = choose|d: Map<u64, nat>| #[trigger] forest(m, d);
    inside(doc, rank, p);
    assert forall|x: NodeId| #[trigger] next.contains(x) implies {
        &&& m.contains_key(x.0)
        &&& forall|d: Map<u64, nat>| #[trigger] forest(m, d) ==> nearest(m, d, x) == Some(root)
    } by {
        let i = next.index_of(x);
        if i < pending.len() - 1 {
            assert(pending[i] == x);
            assert(pending.contains(x));
        } else {
            assert(children(m, p.0)[next.len() - 1 - i] == x);
            assert(children(m, p.0).contains(x));
            assert(edge(m, p.0, x, rank));
            assert(allowed(m, rank, Some(p), m[x.0].kind));
            assert(accepts_child(m[p.0].kind, m[x.0].kind));
            assert(!is_block(m[x.0].kind));
            assert forall|d: Map<u64, nat>| #[trigger] forest(m, d) implies
                nearest(m, d, x) == Some(root) by {
                assert(edge(m, p.0, x, d));
                assert(nearest(m, d, p) == Some(root));
            }
        }
    }
}
}
