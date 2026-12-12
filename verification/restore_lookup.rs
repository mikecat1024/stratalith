use crate::{
    Document, NodeId, kind::block_kind, ordinal::By, restore_model::{Plan, Walk, describes},
    restore_rank::{block, rank, unique}, restore_save::{self, live},
    restore_walk::{self, stack}, wrap::sound,
};
use vstd::prelude::*;

verus! {
pub(crate) open spec fn matches_query(query: By, id: NodeId, index: int) -> bool {
    match query { By::Block(x) => id == x, By::Ordinal(n) => index == n }
}

pub(crate) open spec fn hit(src: Document, ids: Walk, query: By, j: int) -> bool {
    &&& 0 <= j < ids.len()
    &&& block(src, ids, j)
    &&& matches_query(query, ids[j], rank(src, ids, j) as int)
}

pub(crate) open spec fn answer(src: Document, ids: Walk, query: By, r: Option<(NodeId,usize)>) -> bool {
    &&& r.is_some() ==> exists|j: int| #[trigger] hit(src, ids, query, j)
    &&& forall|j: int| #[trigger] hit(src, ids, query, j) ==>
        r == Some((ids[j], rank(src, ids, j) as usize))
}

pub(crate) open spec fn index_of(src: Document, ids: Walk, id: NodeId, r: Option<usize>) -> bool {
    answer(src, ids, By::Block(id), match r { Some(i) => Some((id, i)), None => None })
}

pub(crate) open spec fn at_index(src: Document, ids: Walk, i: usize, r: Option<NodeId>) -> bool {
    answer(src, ids, By::Ordinal(i), match r { Some(id) => Some((id, i)), None => None })
}

pub(crate) open spec fn searching(
    src: Document, query: By, pending: Walk, i: int, n: int,
) -> bool {
    forall|plan: Plan, raw: Seq<u8>| #[trigger] describes(src, plan, raw) ==> {
        &&& 0 <= i <= plan.ids.len()
        &&& pending == stack(src, plan, i)
        &&& n == rank(src, plan.ids, i)
        &&& forall|j: int| #[trigger] hit(src, plan.ids, query, j) ==> j >= i
    }
}

pub(crate) proof fn start(src: Document, query: By)
    requires sound(src),
    ensures live(src, src.blocks@.reverse()), searching(src, query, src.blocks@.reverse(), 0, 0),
{
    restore_save::start(src, seq![]);
    assert forall|plan: Plan, raw: Seq<u8>| #[trigger] describes(src, plan, raw) implies {
        &&& 0 <= 0 <= plan.ids.len()
        &&& src.blocks@.reverse() == stack(src, plan, 0)
        &&& 0 == rank(src, plan.ids, 0)
        &&& forall|j: int| #[trigger] hit(src, plan.ids, query, j) ==> j >= 0
    } by {
        restore_walk::start(src, plan, raw);
    }
}

proof fn current(src: Document, query: By, pending: Walk, i: int, n: int, plan: Plan, raw: Seq<u8>)
    requires searching(src, query, pending, i, n), pending.len() > 0, describes(src, plan, raw),
    ensures
        0 <= i < plan.ids.len(), pending.last() == plan.ids[i],
        rank(src, plan.ids, i) == n,
        stack(src, plan, i+1) == pending.drop_last()
            + src.arena.nodes@[pending.last().0].children@.reverse(),
{
    if i == plan.ids.len() {
        restore_walk::start(src, plan, raw);
        assert(false);
    }
    restore_walk::next(src, plan, raw, i);
}

pub(crate) proof fn visit(src: Document, query: By, pending: Walk, i: int, n: int)
    requires sound(src), live(src, pending), pending.len() > 0, searching(src, query, pending, i, n),
    ensures ({
        let id = pending.last();
        let node = src.arena.nodes@[id.0];
        let b = block_kind(node.kind);
        let next = pending.drop_last() + node.children@.reverse();
        &&& live(src, next)
        &&& if b && matches_query(query, id, n) {
            forall|plan: Plan, raw: Seq<u8>| #[trigger] describes(src, plan, raw)
                ==> answer(src, plan.ids, query, Some((id, n as usize)))
        } else {
            searching(src, query, next, i+1, if b { n+1 } else { n })
        }
    }),
{
    restore_save::descend(src, pending);
    let id = pending.last();
    let node = src.arena.nodes@[id.0];
    let b = block_kind(node.kind);
    let next = pending.drop_last() + node.children@.reverse();
    if b && matches_query(query, id, n) {
        assert forall|plan: Plan, raw: Seq<u8>| #[trigger] describes(src, plan, raw)
            implies answer(src, plan.ids, query, Some((id, n as usize))) by {
            current(src, query, pending, i, n, plan, raw);
            let ids = plan.ids;
            assert(hit(src, ids, query, i));
            assert forall|j: int| #[trigger] hit(src, ids, query, j) implies
                Some((id, n as usize)) == Some((ids[j], rank(src,ids,j) as usize)) by {
                if query is Ordinal { unique(src,ids,i,j); }
                assert(i == j);
            }
        }
    } else {
        assert forall|plan: Plan, raw: Seq<u8>| #[trigger] describes(src, plan, raw) implies {
            &&& 0 <= i+1 <= plan.ids.len()
            &&& next == stack(src, plan, i+1)
            &&& (if b { n+1 } else { n }) == rank(src, plan.ids, i+1)
            &&& forall|j: int| #[trigger] hit(src, plan.ids, query, j) ==> j >= i+1
        } by {
            current(src, query, pending, i, n, plan, raw);
            assert(!hit(src, plan.ids, query, i));
        }
    }
}

pub(crate) proof fn finish(src: Document, query: By, pending: Walk, i: int, n: int)
    requires searching(src, query, pending, i, n), pending.len() == 0 || i == u32::MAX,
    ensures forall|plan: Plan, raw: Seq<u8>| #[trigger] describes(src, plan, raw)
        ==> answer(src, plan.ids, query, None),
{
    assert forall|plan: Plan, raw: Seq<u8>| #[trigger] describes(src, plan, raw)
        implies answer(src, plan.ids, query, None) by {
        if i < plan.ids.len() {
            restore_walk::next(src, plan, raw, i);
            assert(false);
        }
    }
}
}
