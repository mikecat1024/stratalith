use crate::{Document, NodeId, forest::{edge, forest, sibling_membership},
    order::{Order, insert, order}, restore_model::{Walk, live_before, original}, wrap::sound};
use vstd::prelude::*;

verus! {
pub(crate) open spec fn covered(src: Document, ids: Walk, q: Order) -> bool {
    forall|p: Option<NodeId>| #![trigger q[p]] live_before(p, ids.len() as int) ==> {
        let list = order(src)[original(ids, p)];
        forall|k: int| 0 <= k < list.len() ==>
            ids.contains(#[trigger] list[k]) == (k < q[p].len())
    }
}

pub(crate) proof fn start(src: Document, q: Order)
    requires forall|p: Option<NodeId>| (#[trigger] q[p]).len() == 0,
    ensures covered(src, seq![], q),
{
}
}

verus! {
proof fn earlier(ids: Walk, p: Option<NodeId>, id: NodeId)
    requires live_before(p, ids.len() as int), !ids.contains(id),
    ensures original(ids, p) != Some(id),
{
    if let Some(x) = p { assert(ids.contains(ids[x.0 as int])); }
}

proof fn pushed(ids: Walk, id: NodeId, x: NodeId)
    ensures ids.push(id).contains(x) == (ids.contains(x) || x == id),
{
    let next = ids.push(id);
    if next.contains(x) {
        let i = choose|i: int| 0 <= i < next.len() && next[i] == x;
        if i < ids.len() { assert(ids[i] == x); }
    }
    if ids.contains(x) {
        let i = choose|i: int| 0 <= i < ids.len() && ids[i] == x;
        assert(next[i] == x);
    }
    assert(next[ids.len() as int] == id);
}

pub(crate) proof fn advance(
    src: Document, ids: Walk, q: Order, p: Option<NodeId>, id: NodeId,
)
    requires sound(src), ids.no_duplicates(), ids.len() < u32::MAX,
        covered(src, ids, q), live_before(p, ids.len() as int),
        q[p].len() < order(src)[original(ids, p)].len(),
        order(src)[original(ids, p)][q[p].len() as int] == id,
        q[Some(NodeId(ids.len() as u64))].len() == 0,
        forall|j: int| 0 <= j < ids.len() ==> {
            let x = #[trigger] ids[j];
            &&& src.arena.nodes@.contains_key(x.0)
            &&& exists|z: Option<NodeId>| live_before(z, j)
                && src.arena.nodes@[x.0].parent == #[trigger] original(ids, z)
        },
    ensures
        !ids.contains(id), src.arena.nodes@.contains_key(id.0),
        src.arena.nodes@[id.0].parent == original(ids, p),
        covered(src, ids.push(id), insert(q, p, q[p].len() as int, NodeId(ids.len() as u64))),
{
    let n = ids.len() as int;
    let m = src.arena.nodes@;
    let d = choose|d: Map<u64, nat>| #[trigger] forest(m, d);
    let parent = original(ids, p);
    let index = q[p].len() as int;
    let fresh = NodeId(n as u64);
    let next = ids.push(id);
    let out = insert(q, p, index, fresh);
    assert(order(src)[parent].contains(id));
    sibling_membership(m, src.blocks@, d, parent, id);
    assert(!ids.contains(id));
    earlier(ids, p, id);

    // The newly opened child list cannot contain any earlier visit.
    assert forall|j: int| 0 <= j < n implies m[(#[trigger] ids[j]).0].parent != Some(id) by {
        let z = choose|z: Option<NodeId>| live_before(z, j)
            && m[ids[j].0].parent == #[trigger] original(ids, z);
        earlier(ids, z, id);
    }
    assert forall|r: Option<NodeId>| #![trigger out[r]] live_before(r, next.len() as int) implies {
        let list = order(src)[original(next, r)];
        forall|k: int| 0 <= k < list.len() ==>
            next.contains(#[trigger] list[k]) == (k < out[r].len())
    } by {
        let a = original(next, r);
        let list = order(src)[a];
        if r == Some(fresh) {
            assert(a == Some(id));
            assert(out[r].len() == 0);
        } else {
            assert(live_before(r, n));
            assert(a == original(ids, r));
            if a == parent && r.is_some() {
                assert(ids[r.unwrap().0 as int] == ids[p.unwrap().0 as int]);
                assert(r == p);
            }
        }
        assert forall|k: int| 0 <= k < list.len() implies
            next.contains(#[trigger] list[k]) == (k < out[r].len()) by {
            let x = list[k];
            pushed(ids, id, x);
            assert(list.contains(x));
            sibling_membership(m, src.blocks@, d, a, x);
            if r == Some(fresh) {
                if ids.contains(x) {
                    let j = choose|j: int| 0 <= j < n && ids[j] == x;
                    assert(m[ids[j].0].parent != Some(id));
                }
            } else {
                assert(ids.contains(x) == (k < q[r].len()));
                if x == id {
                    assert(r == p);
                    assert(list[k] == list[index]);
                    assert(k == index);
                }
            }
        }
    }
}

proof fn reached(src: Document, ids: Walk, q: Order, d: Map<u64, nat>, key: u64)
    requires sound(src), forest(src.arena.nodes@, d), src.arena.nodes@.contains_key(key),
        covered(src, ids, q), ids.len() <= u32::MAX,
        forall|p: Option<NodeId>| live_before(p, ids.len() as int)
            ==> (#[trigger] q[p]).len() == order(src)[original(ids, p)].len(),
    ensures ids.contains(NodeId(key)),
    decreases d[key],
{
    let m = src.arena.nodes@;
    let parent = m[key].parent;
    let p = if let Some(x) = parent {
        assert(edge(m, x.0, NodeId(key), d));
        reached(src, ids, q, d, x.0);
        let i = choose|i: int| 0 <= i < ids.len() && ids[i] == x;
        Some(NodeId(i as u64))
    } else {
        None
    };
    assert(live_before(p, ids.len() as int));
    assert(original(ids, p) == parent);
    let list = order(src)[parent];
    sibling_membership(m, src.blocks@, d, parent, NodeId(key));
    assert(list.contains(NodeId(key)));
    let k = choose|k: int| 0 <= k < list.len() && list[k] == NodeId(key);
    assert(k < q[p].len());
    assert(ids.contains(list[k]));
}

pub(crate) proof fn finish(src: Document, ids: Walk, q: Order)
    requires sound(src), covered(src, ids, q), ids.len() <= u32::MAX,
        forall|p: Option<NodeId>| live_before(p, ids.len() as int)
            ==> (#[trigger] q[p]).len() == order(src)[original(ids, p)].len(),
    ensures forall|k: u64| #[trigger] src.arena.nodes@.contains_key(k) ==> ids.contains(NodeId(k)),
{
    let d = choose|d: Map<u64, nat>| #[trigger] forest(src.arena.nodes@, d);
    assert forall|k: u64| #[trigger] src.arena.nodes@.contains_key(k)
        implies ids.contains(NodeId(k)) by {
        reached(src, ids, q, d, k);
    }
}
}
