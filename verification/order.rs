use crate::{Document, NodeId, ListTarget, forest::{forest, sibling_membership},
    relocate::{siblings, moved, spliced, splice}};
use vstd::prelude::*;

verus! {
pub(crate) type Order = IMap<Option<NodeId>, Seq<NodeId>>;

// None denotes the root sequence. Unissued IDs have empty child sequences.
pub(crate) open spec fn order(doc: Document) -> Order {
    IMap::new(|_: Option<NodeId>| true,
        |p: Option<NodeId>| siblings(doc.arena.nodes@, doc.blocks@, p))
}

pub(crate) open spec fn insert(q: Order, p: Option<NodeId>, i: int, id: NodeId) -> Order {
    q.insert(p, q[p].insert(i, id))
}

pub(crate) open spec fn outer(doc: Document, b: NodeId, id: NodeId) -> Order {
    let p = doc.arena.nodes@[b.0].parent;
    let q = order(doc);
    insert(q, p, q[p].index_of_first(b).unwrap(), id)
}

pub(crate) open spec fn item(q: Order, list: NodeId, id: NodeId) -> Order {
    insert(q, Some(list), q[Some(list)].len() as int, id)
}

pub(crate) open spec fn prepared(doc: Document, b: NodeId, target: Option<ListTarget>) -> Order {
    let first = NodeId(doc.arena.next_id);
    match target {
        None => outer(doc, b, first),
        Some(ListTarget::Existing(list)) => item(order(doc), list, first),
        Some(ListTarget::New(_)) => item(outer(doc, b, first), first, NodeId((first.0+1) as u64)),
    }
}

pub(crate) open spec fn moved_block(q: Order, from: Option<NodeId>, b: NodeId, into: NodeId) -> Order {
    q.insert(from, q[from].remove(q[from].index_of(b))).insert(Some(into), seq![b])
}

pub(crate) open spec fn step(q: Order, p: crate::mixed::Parents, base: int, e: crate::Edit) -> Order {
    let first = NodeId(base as u64);
    let second = NodeId((base+1) as u64);
    match e {
        crate::Edit::WrapInQuote(b) => {
            let from = p[b.0];
            let added = insert(q, from, q[from].index_of_first(b).unwrap(), first);
            moved_block(added, from, b, first)
        },
        crate::Edit::WrapInList { block: b, list: ListTarget::New(_) } => {
            let from = p[b.0];
            let added = insert(q, from, q[from].index_of_first(b).unwrap(), first);
            moved_block(item(added, first, second), from, b, second)
        },
        crate::Edit::WrapInList { block: b, list: ListTarget::Existing(list) } =>
            moved_block(item(q, list, first), p[b.0], b, first),
        _ => q,
    }
}

pub(crate) open spec fn batch(
    q: Order, p: crate::mixed::Parents, base: int, es: Seq<crate::Edit>, i: int,
) -> Order
    decreases i,
{
    if i <= 0 { q } else {
        step(batch(q, p, base, es, i-1), crate::mixed::parent_batch(p, base, es, i-1),
            base + crate::wrapping::budget(es, i-1), es[i-1])
    }
}

pub(crate) proof fn same(a: Document, b: Document)
    requires crate::mixed::same_shape(a, b),
    ensures order(a) == order(b),
{
    assert forall|p: Option<NodeId>| #[trigger] order(a)[p] == order(b)[p] by {
        if let Some(x) = p {
            if a.arena.nodes@.contains_key(x.0) {
                assert(a.arena.nodes@[x.0].children@ == b.arena.nodes@[x.0].children@);
            }
        }
    }
    assert(order(a) =~= order(b));
}

pub(crate) proof fn move_order(a: Document, b: Document, block: NodeId, into: NodeId)
    requires crate::wrap::sound(a), a.arena.nodes@.contains_key(block.0),
        a.arena.nodes@[block.0].parent != Some(into),
        order(a)[Some(into)].len() == 0,
        moved(a.arena.nodes@, a.blocks@, b.arena.nodes@, b.blocks@, block, Some(into), 0),
    ensures order(b) == moved_block(order(a), a.arena.nodes@[block.0].parent, block, into),
{
    let m = a.arena.nodes@;
    let n = b.arena.nodes@;
    let d = choose|d: Map<u64, nat>| #[trigger] forest(m, d);
    let from = m[block.0].parent;
    let to = Some(into);
    sibling_membership(m, a.blocks@, d, from, block);
    let expected = moved_block(order(a), from, block, into);
    assert forall|p: Option<NodeId>| #[trigger] order(b)[p] == expected[p] by {
        let x = siblings(m, a.blocks@, p);
        let y = siblings(n, b.blocks@, p);
        assert(spliced(x, y, p, from, to, block, 0));
        let mid = choose|mid: Seq<NodeId>| #[trigger] splice(x, mid, y, p, from, to, block, 0);
        if p == from {
            let i = choose|i: int| 0 <= i < x.len() && x[i] == block && mid == #[trigger] x.remove(i);
            assert(x.index_of(block) == i);
        } else if p == to {
            assert(y =~= seq![block]);
        }
    }
    assert(order(b) =~= expected);
}
}
