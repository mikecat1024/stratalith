use crate::{
    BlockSpan, Document, NodeId, TextBlockPosition, preorder::preorder, restore_equiv::names,
    restore_model::{Plan, Walk, describes}, restore_reindex::{reindex, serial},
    restore_walk::{self, stack}, span_order::{in_order, order_for, ordered},
    validation, wrap::sound, wrapping::in_bounds,
};
use vstd::prelude::*;

verus! {
type Range = [TextBlockPosition; 2];

pub(crate) open spec fn position(
    f: Map<u64, NodeId>, p: TextBlockPosition, q: TextBlockPosition,
) -> bool {
    &&& f.contains_key(q.block.0)
    &&& f[q.block.0] == p.block
    &&& q.offset == p.offset && q.affinity == p.affinity
}

// The decoder numbers the full preorder, including inline nodes. Reconstruct
// the pending stack at each index to relate those numbers to selection order.
spec fn stacks(doc: Document, plan: Plan) -> Seq<Walk> {
    Seq::new(plan.ids.len()+1, |i: int| stack(doc, plan, i))
}

proof fn traversal(doc: Document, plan: Plan, raw: Seq<u8>)
    requires describes(doc, plan, raw),
    ensures preorder(doc, plan.ids, stacks(doc, plan)),
{
    crate::restore_width::size(doc, plan, raw);
    restore_walk::start(doc, plan, raw);
    let states = stacks(doc, plan);
    let ids = plan.ids;
    assert(states.last() == stack(doc, plan, ids.len() as int));
    assert forall|i: int| 0 <= i < ids.len() implies {
        &&& (#[trigger] states[i]).len() > 0
        &&& states[i].last() == ids[i]
        &&& states[i+1] == states[i].drop_last() + doc.arena.nodes@[ids[i].0].children@.reverse()
    } by {
        restore_walk::next(doc, plan, raw, i);
    }
}

proof fn index(ids: Walk, dst: Document, p: TextBlockPosition, q: TextBlockPosition)
    requires ids.no_duplicates(), ids.len() <= u32::MAX,
        serial(ids).contains(q.block), position(names(ids, dst), p, q),
    ensures ids.index_of(p.block) == serial(ids).index_of(q.block),
        ids.index_of(p.block) == q.block.0,
{
    let fresh = serial(ids);
    let i = fresh.index_of(q.block);
    assert(fresh[i] == q.block);
    assert(i == q.block.0);
    assert(ids[i] == p.block);
    assert(ids.contains(p.block));
    assert(ids[ids.index_of(p.block)] == ids[i]);
}

pub(crate) open spec fn same_range(
    f: Map<u64, NodeId>, before: BlockSpan, after: BlockSpan, x: Range, y: Range,
) -> bool {
    &&& position(f, x[0], y[0])
    &&& position(f, x[1], y[1])
    &&& (x[0] == before.anchor) == (y[0] == after.anchor)
}

pub(crate) open spec fn preserved(
    src: Document, before: BlockSpan, dst: Document, after: BlockSpan, f: Map<u64, NodeId>,
) -> bool {
    &&& exists|x: Range, y: Range| #[trigger] ordered(src, before, x)
        && #[trigger] ordered(dst, after, y)
    &&& forall|x: Range, y: Range| #[trigger] ordered(src, before, x)
        && #[trigger] ordered(dst, after, y) ==> same_range(f, before, after, x, y)
}

fn endpoints(doc: &Document, span: BlockSpan) -> (r: Range)
    requires sound(*doc), in_bounds(*doc, span.anchor), in_bounds(*doc, span.focus),
    ensures ordered(*doc, span, r),
{
    proof { validation::span_bounds(*doc, span); }
    span.ordered_endpoints(doc).unwrap()
}

pub(crate) fn verify(
    src: &Document, before: BlockSpan, dst: &Document, after: BlockSpan,
    plan: Ghost<Plan>, raw: Ghost<Seq<u8>>,
)
    requires
        describes(*src, plan@, raw@), describes(*dst, reindex(plan@), raw@),
        in_bounds(*src, before.anchor), in_bounds(*src, before.focus),
        in_bounds(*dst, after.anchor), in_bounds(*dst, after.focus),
        position(names(plan@.ids, *dst), before.anchor, after.anchor),
        position(names(plan@.ids, *dst), before.focus, after.focus),
    ensures preserved(*src, before, *dst, after, names(plan@.ids, *dst)),
{
    let first = endpoints(src, before);
    let second = endpoints(dst, after);
    proof {
        let ids = plan@.ids;
        let fresh = serial(ids);
        let f = names(ids, *dst);
        traversal(*src, plan@, raw@);
        traversal(*dst, reindex(plan@), raw@);
        assert(fresh.contains(after.anchor.block));
        assert(fresh.contains(after.focus.block));
        index(ids, *dst, before.anchor, after.anchor);
        index(ids, *dst, before.focus, after.focus);
        assert((before.anchor.block == before.focus.block)
            == (after.anchor.block == after.focus.block));
        assert forall|x: Range, y: Range| #[trigger] ordered(*src, before, x)
            && #[trigger] ordered(*dst, after, y) implies same_range(f, before, after, x, y) by {
            order_for(*src, before, x, ids, stacks(*src, plan@));
            order_for(*dst, after, y, fresh, stacks(*dst, reindex(plan@)));
            assert(in_order(ids, before, x) && in_order(fresh, after, y));
        }
        assert(same_range(f, before, after, first, second));
    }
}
}
