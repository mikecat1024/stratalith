use crate::{
    Document, NodeId,
    field::word,
    forest::{forest, sibling_membership},
    order::{Order, insert, order},
    payload::record,
    restore_cover::{self as cover, covered},
    restore_frontier::{self as queue, frontier},
    restore_model::{Plan, Slots, Walk, describes, entry, live_before, original, placed, storable},
    snapshot_shape::children,
    trace::{keys, live_bound},
};
use vstd::prelude::*;

verus! {
spec fn blank() -> Order {
    IMap::new(|_: Option<NodeId>| true, |_: Option<NodeId>| Seq::<NodeId>::empty())
}

// A prefix of the preorder enumeration, before assigning bytes to its records.
spec fn route(src: Document, ids: Walk, todo: Seq<Slots>, orders: Seq<Order>) -> bool {
    let n = ids.len();
    &&& n <= src.arena.nodes@.dom().len()
    &&& ids.no_duplicates()
    &&& todo.len() == n+1 && orders.len() == n+1
    &&& todo[0] == children(None, src.blocks@.len() as u32) && orders[0] == blank()
    &&& forall|j: int| 0 <= j < n ==> #[trigger] placed(src, ids, todo, orders, j)
    &&& covered(src, ids, orders.last())
    &&& frontier(src, ids, todo.last(), orders.last())
}

proof fn visited(src: Document, ids: Walk, todo: Seq<Slots>, orders: Seq<Order>)
    requires route(src, ids, todo, orders),
    ensures forall|j: int| 0 <= j < ids.len() ==> {
        let x = #[trigger] ids[j];
        &&& src.arena.nodes@.contains_key(x.0)
        &&& exists|p: Option<NodeId>| live_before(p, j)
            && src.arena.nodes@[x.0].parent == #[trigger] original(ids, p)
    },
{
    assert forall|j: int| 0 <= j < ids.len() implies {
        let x = #[trigger] ids[j];
        &&& src.arena.nodes@.contains_key(x.0)
        &&& exists|p: Option<NodeId>| live_before(p, j)
            && src.arena.nodes@[x.0].parent == #[trigger] original(ids, p)
    } by {
        assert(placed(src, ids, todo, orders, j));
        assert(original(ids, todo[j][0].0) == src.arena.nodes@[ids[j].0].parent);
    }
}

proof fn bound(src: Document, ids: Walk)
    requires ids.no_duplicates(),
        forall|j: int| 0 <= j < ids.len() ==> src.arena.nodes@.contains_key((#[trigger] ids[j]).0),
    ensures ids.len() <= src.arena.nodes@.dom().len(),
{
    let live = src.arena.nodes@.dom();
    assert forall|k: u64| #[trigger] keys(ids).to_set().contains(k) implies live.contains(k) by {
        assert(keys(ids).contains(k));
        let j = keys(ids).index_of(k);
        assert(ids[j].0 == k);
    }
    live_bound(ids, live);
}

proof fn extend(src: Document, ids: Walk, todo: Seq<Slots>, orders: Seq<Order>, id: NodeId)
    requires storable(src), route(src, ids, todo, orders), todo.last().len() > 0,
        id == order(src)[original(ids, todo.last()[0].0)][todo.last()[0].1 as int],
    ensures ({
        let (p, k) = todo.last()[0];
        let fresh = NodeId(ids.len() as u64);
        let count = src.arena.nodes@[id.0].children@.len() as u32;
        let pending = children(Some(fresh), count) + todo.last().skip(1);
        route(src, ids.push(id), todo.push(pending), orders.push(insert(orders.last(), p, k as int, fresh)))
    }),
{
    hide(crate::layout::fits);
    let n = ids.len() as int;
    let m = src.arena.nodes@;
    let slots = todo.last();
    let q = orders.last();
    let (p,k) = slots[0];
    let parent = original(ids,p);
    let fresh = NodeId(n as u64);
    queue::head(src, ids, slots, q);
    let d = choose|d: Map<u64,nat>| #[trigger] forest(m,d);
    sibling_membership(m,src.blocks@,d,parent,id);
    assert(order(src)[parent].contains(id));
    assert(m.contains_key(id.0));
    assert(!ids.contains(order(src)[parent][k as int]));
    visited(src, ids, todo, orders);
    let next = ids.push(id);
    assert(next.no_duplicates());
    assert forall|j: int| 0 <= j < next.len() implies m.contains_key((#[trigger] next[j]).0) by {
        if j < n { assert(ids[j] == next[j]); }
    }
    bound(src, next);
    queue::fresh(src, ids, slots, q);
    cover::advance(src, ids, q, p, id);
    queue::advance(src, ids, slots, q, id);
    let ts = todo.push(children(Some(fresh), m[id.0].children@.len() as u32) + slots.skip(1));
    let qs = orders.push(insert(q,p,k as int,fresh));
    assert forall|j: int| 0 <= j < next.len() implies #[trigger] placed(src,next,ts,qs,j) by {
        if j < n {
            assert(placed(src,ids,todo,orders,j));
        }
        let par = ts[j][0].0;
        assert(live_before(par, j));
        if let Some(x) = par { assert(next[x.0 as int] == ids[x.0 as int]); }
        assert(original(next,par) == original(ids,par));
    }
}

// Finite source order and the format determine the complete byte stream.
spec fn suffix(src: Document, ids: Walk, i: int) -> Seq<u8>
    decreases ids.len() - i,
{
    if i >= ids.len() { seq![] } else {
        let node = src.arena.nodes@[ids[i].0];
        record(node.kind, node.children@.len() as u32, suffix(src, ids, i+1))
    }
}

proof fn complete(src: Document, ids: Walk, todo: Seq<Slots>, orders: Seq<Order>)
    requires storable(src), route(src, ids, todo, orders), todo.last().len() == 0,
    ensures exists|plan: Plan, bytes: Seq<u8>| #[trigger] describes(src, plan, bytes),
{
    let q = orders.last();
    let m = src.arena.nodes@;
    assert forall|p: Option<NodeId>| live_before(p,ids.len() as int)
        implies (#[trigger] q[p]).len() == order(src)[original(ids,p)].len() by {
        queue::done(src, ids, todo.last(), q, p);
    }
    cover::finish(src, ids, q);
    visited(src, ids, todo, orders);
    assert forall|k: u64| #[trigger] m.contains_key(k) == ids.contains(NodeId(k)) by {
        if ids.contains(NodeId(k)) {
            let j = ids.index_of(NodeId(k));
            assert(ids[j] == NodeId(k));
        }
    }
    let body = Seq::new(ids.len()+1, |i: int| suffix(src, ids, i));
    let bytes = word(src.blocks@.len() as u32) + body[0];
    let plan = Plan { ids, todo, orders, body };
    assert forall|j: int| 0 <= j < ids.len() implies #[trigger] entry(src, plan, j) by {
        assert(placed(src, ids, todo, orders, j));
        assert(body[j] == suffix(src, ids, j));
        assert(body[j+1] == suffix(src, ids, j+1));
    }
    assert(body[ids.len() as int].len() == 0);
    assert(describes(src, plan, bytes));
}

proof fn enumerate(src: Document, ids: Walk, todo: Seq<Slots>, orders: Seq<Order>)
    requires storable(src), route(src, ids, todo, orders),
    ensures exists|plan: Plan, bytes: Seq<u8>| #[trigger] describes(src, plan, bytes),
    decreases src.arena.nodes@.dom().len() - ids.len(),
{
    if todo.last().len() == 0 {
        complete(src, ids, todo, orders);
    } else {
        let (p,k) = todo.last()[0];
        let id = order(src)[original(ids, p)][k as int];
        extend(src, ids, todo, orders, id);
        let fresh = NodeId(ids.len() as u64);
        let count = src.arena.nodes@[id.0].children@.len() as u32;
        let pending = children(Some(fresh), count) + todo.last().skip(1);
        let q = insert(orders.last(), p, k as int, fresh);
        enumerate(src, ids.push(id), todo.push(pending), orders.push(q));
    }
}

pub(crate) proof fn exists_plan(src: Document)
    requires storable(src),
    ensures exists|plan: Plan, bytes: Seq<u8>| #[trigger] describes(src, plan, bytes),
{
    let q = blank();
    assert forall|p: Option<NodeId>| (#[trigger] q[p]).len() == 0 by {}
    cover::start(src, q);
    queue::start(src, q);
    let todo = seq![children(None, src.blocks@.len() as u32)];
    enumerate(src, seq![], todo, seq![q]);
}
}
