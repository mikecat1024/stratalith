use crate::{Document, NodeId, NodeKind, order::{order, Order, insert},
    snapshot_shape::{children, Slot}, layout, field::word, payload::record,
    payload_injective::same, wrap::sound};
use vstd::prelude::*;

verus! {
pub(crate) type Walk = Seq<NodeId>;
pub(crate) type Slots = Seq<Slot<NodeId>>;

pub(crate) open spec fn original(ids: Walk, p: Option<NodeId>) -> Option<NodeId> {
    match p { None => None, Some(id) => Some(ids[id.0 as int]) }
}

pub(crate) open spec fn live_before(p: Option<NodeId>, i: int) -> bool {
    p.is_none() || p.unwrap().0 < i
}

pub(crate) open spec fn matches_node(src: Document, ids: Walk, dst: Document, j: int) -> bool {
    let m = src.arena.nodes@;
    let n = dst.arena.nodes@;
    let a = ids[j].0;
    let b = j as u64;
    &&& m.contains_key(a) && n.contains_key(b)
    &&& live_before(n[b].parent, j)
    &&& m[a].parent == original(ids, n[b].parent)
    &&& same(m[a].kind, n[b].kind)
}

pub(crate) open spec fn aligned(src: Document, ids: Walk, dst: Document, i: int) -> bool {
    &&& 0 <= i <= ids.len()
    &&& dst.arena.next_id == i
    &&& sound(dst)
    &&& forall|j: int| 0 <= j < i ==> #[trigger] matches_node(src, ids, dst, j)
}
}

verus! {
// A preorder description of the source. The logical ordinals refer to
// positions in ids, regardless of the document's own allocation history.
pub(crate) struct Plan {
    pub ids: Walk,
    pub todo: Seq<Slots>,
    pub orders: Seq<Order>,
    pub body: Seq<Seq<u8>>,
}

pub(crate) open spec fn kind_at(src: Document, plan: Plan, i: int) -> NodeKind {
    src.arena.nodes@[plan.ids[i].0].kind
}

pub(crate) open spec fn count_at(src: Document, plan: Plan, i: int) -> u32 {
    src.arena.nodes@[plan.ids[i].0].children@.len() as u32
}

// The file format bounds are independent of the encoder and its result.
pub(crate) open spec fn storable(src: Document) -> bool {
    let m = src.arena.nodes@;
    &&& sound(src)
    &&& m.dom().len() <= u32::MAX
    &&& src.blocks@.len() <= u32::MAX
    &&& forall|k: u64| #[trigger] m.contains_key(k) ==>
        m[k].children@.len() <= u32::MAX && layout::fits(m[k].kind)
}

pub(crate) open spec fn placed(
    src: Document, ids: Walk, todo: Seq<Slots>, orders: Seq<Order>, i: int,
) -> bool {
    let id = ids[i];
    let (p, index) = todo[i][0];
    let fresh = NodeId(i as u64);
    let source = src.arena.nodes@[id.0];
    &&& src.arena.nodes@.contains_key(id.0)
    &&& todo[i].len() > 0 && live_before(p, i)
    &&& source.parent == original(ids, p)
    &&& index < order(src)[source.parent].len() && order(src)[source.parent][index as int] == id
    &&& index == orders[i][p].len()
    &&& orders[i+1] == insert(orders[i], p, index as int, fresh)
    &&& todo[i+1] == children(Some(fresh), source.children@.len() as u32) + todo[i].skip(1)
}

pub(crate) open spec fn entry(src: Document, plan: Plan, i: int) -> bool {
    let k = kind_at(src, plan, i);
    let n = count_at(src, plan, i);
    &&& placed(src, plan.ids, plan.todo, plan.orders, i)
    &&& src.arena.nodes@[plan.ids[i].0].children@.len() <= u32::MAX && layout::fits(k)
    &&& plan.body[i] == record(k, n, plan.body[i+1])
}

pub(crate) open spec fn describes(src: Document, plan: Plan, raw: Seq<u8>) -> bool {
    let ids = plan.ids;
    let n = ids.len() as int;
    let roots = src.blocks@.len() as u32;
    &&& sound(src)
    &&& ids.no_duplicates() && n <= u32::MAX && src.blocks@.len() <= u32::MAX
    &&& forall|k: u64| #[trigger] src.arena.nodes@.contains_key(k) == ids.contains(NodeId(k))
    &&& plan.orders.len() == n + 1 && plan.todo.len() == n + 1 && plan.body.len() == n + 1
    &&& plan.orders[0] == IMap::new(|_: Option<NodeId>| true, |_: Option<NodeId>| Seq::<NodeId>::empty())
    &&& plan.todo[0] == children(None, roots)
    &&& raw == word(roots) + plan.body[0]
    &&& forall|j: int| 0 <= j < n ==> #[trigger] entry(src, plan, j)
    &&& plan.todo[n].len() == 0 && plan.body[n].len() == 0
}
}
