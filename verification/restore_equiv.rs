use crate::{Document, NodeId, order::{Order, order}, payload_injective::same,
    restore_model::{Walk, aligned, live_before, matches_node, original}, wrap::sound};
use vstd::prelude::*;

verus! {
pub(crate) open spec fn renamed(src: Document, ids: Walk, out: Order) -> bool {
    forall|p: Option<NodeId>| live_before(p, ids.len() as int) ==> {
        let before = order(src)[original(ids, p)];
        &&& (#[trigger] out[p]).len() == before.len()
        &&& forall|k: int| 0 <= k < out[p].len() ==> {
            let child = #[trigger] out[p][k];
            &&& child.0 < ids.len()
            &&& ids[child.0 as int] == before[k]
        }
    }
}

pub(crate) open spec fn translate(f: Map<u64, NodeId>, p: Option<NodeId>) -> Option<NodeId> {
    match p { None => None, Some(id) => Some(f[id.0]) }
}

pub(crate) open spec fn siblings(
    src: Document, dst: Document, f: Map<u64, NodeId>, p: Option<NodeId>,
) -> bool {
    let before = order(src)[translate(f, p)];
    let after = order(dst)[p];
    &&& before.len() == after.len()
    &&& forall|k: int| 0 <= k < after.len() ==> {
        let child = #[trigger] after[k];
        &&& f.contains_key(child.0)
        &&& f[child.0] == before[k]
    }
}

// Local IDs may change freely. The bijection must preserve all node attributes,
// parent edges and sibling positions, including positions in the root sequence.
pub(crate) open spec fn isomorphism(src: Document, dst: Document, f: Map<u64, NodeId>) -> bool {
    let m = src.arena.nodes@;
    let n = dst.arena.nodes@;
    &&& f.dom() == n.dom()
    &&& forall|x: u64, y: u64| f.contains_key(x) && f.contains_key(y)
        && #[trigger] f[x] == #[trigger] f[y] ==> x == y
    &&& forall|k: u64| #[trigger] m.contains_key(k) ==>
        exists|x: u64| f.contains_key(x) && #[trigger] f[x] == NodeId(k)
    &&& forall|x: u64| #[trigger] f.contains_key(x) ==> {
        let y = f[x].0;
        &&& m.contains_key(y)
        &&& same(m[y].kind, n[x].kind)
        &&& m[y].parent == translate(f, n[x].parent)
    }
    &&& forall|p: Option<NodeId>| p.is_none() || f.contains_key(p.unwrap().0)
        ==> #[trigger] siblings(src, dst, f, p)
}

pub(crate) open spec fn equivalent(src: Document, dst: Document) -> bool {
    &&& sound(src)
    &&& sound(dst)
    &&& exists|f: Map<u64, NodeId>| #[trigger] isomorphism(src, dst, f)
}

pub(crate) open spec fn names(ids: Walk, dst: Document) -> Map<u64, NodeId> {
    Map::new(dst.arena.nodes@.dom(), |x: u64| ids[x as int])
}

pub(crate) proof fn finish(src: Document, ids: Walk, dst: Document)
    requires sound(src), ids.no_duplicates(), ids.len() <= u32::MAX,
        forall|k: u64| #[trigger] src.arena.nodes@.contains_key(k) == ids.contains(NodeId(k)),
        aligned(src, ids, dst, ids.len() as int), renamed(src, ids, order(dst)),
    ensures equivalent(src, dst), isomorphism(src, dst, names(ids, dst)),
{
    hide(same);
    let m = src.arena.nodes@;
    let n = dst.arena.nodes@;
    let f = Map::new(n.dom(), |x: u64| ids[x as int]);
    assert forall|x: u64| #[trigger] f.contains_key(x) == (x < ids.len()) by {
        if x < ids.len() { assert(matches_node(src, ids, dst, x as int)); }
    }
    assert forall|x: u64, y: u64| f.contains_key(x) && f.contains_key(y)
        && #[trigger] f[x] == #[trigger] f[y] implies x == y by {
        assert(ids[x as int] == ids[y as int]);
    }
    assert forall|k: u64| #[trigger] m.contains_key(k) implies
        exists|x: u64| f.contains_key(x) && #[trigger] f[x] == NodeId(k) by {
        let i = choose|i: int| 0 <= i < ids.len() && ids[i] == NodeId(k);
        assert(f.contains_key(i as u64));
        assert(f[i as u64] == NodeId(k));
    }
    assert forall|x: u64| #[trigger] f.contains_key(x) implies {
        let y = f[x].0;
        &&& m.contains_key(y)
        &&& same(m[y].kind, n[x].kind)
        &&& m[y].parent == translate(f, n[x].parent)
    } by {
        assert(matches_node(src, ids, dst, x as int));
        if let Some(p) = n[x].parent { assert(f.contains_key(p.0)); }
    }
    assert forall|p: Option<NodeId>| p.is_none() || f.contains_key(p.unwrap().0)
        implies #[trigger] siblings(src, dst, f, p) by {
        assert(live_before(p, ids.len() as int));
        assert(translate(f, p) == original(ids, p));
        let after = order(dst)[p];
        let before = order(src)[original(ids, p)];
        assert(after.len() == before.len());
        assert forall|k: int| 0 <= k < after.len() implies {
            let child = #[trigger] after[k];
            &&& f.contains_key(child.0)
            &&& f[child.0] == before[k]
        } by {
            assert(after[k].0 < ids.len());
        }
    }
    assert(isomorphism(src, dst, f));
}
}
