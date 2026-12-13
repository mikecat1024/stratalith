use crate::{
    BlockSpan, Document, NodeId, TextBlockPosition, commit, ordinal::{self, By}, order::order,
    resolve::point, resolve_choice::Point, resolve_scan::{correct, projection},
    restore_equiv::{self, names, isomorphism}, restore_model::{Plan, Walk, aligned, describes, storable},
    restore_lookup::hit, restore_rank::{self, block, rank}, restore_reindex::{self, serial, reindex},
    restore_span_order::{self, position}, snapshot_header::{self as header, Endpoint},
    validation, wrap::sound, wrapping::in_bounds,
};
use vstd::prelude::*;

verus! {
spec fn same_site(
    src: Document, dst: Document, f: Map<u64, NodeId>, p: TextBlockPosition, q: TextBlockPosition,
) -> bool {
    exists|x: Point, y: Point| {
        &&& #[trigger] correct(src, p, x)
        &&& #[trigger] correct(dst, q, y)
        &&& f.contains_key(y.0.0) && f[y.0.0] == x.0
        &&& x.1 == y.1
    }
}

fn verify_sites(
    src: &Document, dst: &Document, p: TextBlockPosition, q: TextBlockPosition,
    plan: Ghost<Plan>, raw: Ghost<Seq<u8>>,
)
    requires
        describes(*src, plan@, raw@), describes(*dst, reindex(plan@), raw@),
        aligned(*src, plan@.ids, *dst, plan@.ids.len() as int), order(*dst) == plan@.orders.last(),
        in_bounds(*src, p), in_bounds(*dst, q), position(names(plan@.ids, *dst), p, q),
    ensures same_site(*src, *dst, names(plan@.ids, *dst), p, q),
{
    let a = crate::resolve_pair::valid(src, p);
    let b = crate::resolve_pair::valid(dst, q);
    proof {
        let ids = plan@.ids;
        let f = names(ids, *dst);
        assert(q.block.0 < ids.len());
        crate::restore_sites::project(*src, plan@, raw@, *dst, p.block, q.block);
        crate::resolve_correspond::preserved(ids, projection(*src, p.block),
            projection(*dst, q.block), p, q, point(a), point(b));
        assert(f.contains_key(point(b).0.0));
        assert(f[point(b).0.0] == point(a).0);
    }
}

// The same bijection must witness the tree and both endpoints, including
// the order of the two endpoints in a backwards selection.
pub(crate) closed spec fn preserved(src: Document, before: BlockSpan, dst: Document, after: BlockSpan) -> bool {
    &&& sound(dst)
    &&& in_bounds(dst, after.anchor) && in_bounds(dst, after.focus)
    &&& exists|f: Map<u64, NodeId>| {
        &&& #[trigger] isomorphism(src, dst, f)
        &&& position(f, before.anchor, after.anchor)
        &&& position(f, before.focus, after.focus)
        &&& same_site(src, dst, f, before.anchor, after.anchor)
        &&& same_site(src, dst, f, before.focus, after.focus)
        &&& restore_span_order::preserved(src, before, dst, after, f)
    }
}

spec fn slot(ids: Walk, p: TextBlockPosition) -> int {
    ids.index_of(p.block)
}

spec fn saved(src: Document, ids: Walk, p: TextBlockPosition, ep: Endpoint) -> bool {
    let i = slot(ids, p);
    &&& 0 <= i < ids.len() && ids[i] == p.block
    &&& block(src, ids, i)
    &&& rank(src, ids, i) == ep.0
    &&& ep.1 == p.offset && ep.2 == p.affinity
    &&& header::fits(ep)
}

fn store(doc: &Document, p: TextBlockPosition, plan: Ghost<Plan>, raw: Ghost<Seq<u8>>)
    -> (ep: Endpoint)
    requires describes(*doc, plan@, raw@), in_bounds(*doc, p), p.offset <= u32::MAX,
    ensures saved(*doc, plan@.ids, p, ep),
{
    proof { ordinal::precondition(*doc); }
    let r = header::store(doc, p);
    proof {
        let ids = plan@.ids;
        assert(ids.contains(p.block));
        let i = slot(ids, p);
        assert(ids[i] == p.block);
        assert(block(*doc, ids, i));
        assert(hit(*doc, ids, By::Block(p.block), i));
        restore_rank::bound(*doc, ids, i);
        match r {
            Ok(ep) => ordinal::saved(*doc, plan@, raw@, p.block, Some(ep.0)),
            Err(_) => {
                ordinal::saved(*doc, plan@, raw@, p.block, None);
                assert(false);
            },
        }
    }
    r.unwrap()
}

fn resolve(
    dst: &Document, ep: Endpoint, src: Ghost<Document>, p: Ghost<TextBlockPosition>,
    plan: Ghost<Plan>, raw: Ghost<Seq<u8>>,
) -> (q: TextBlockPosition)
    requires
        describes(src@, plan@, raw@), describes(*dst, reindex(plan@), raw@),
        aligned(src@, plan@.ids, *dst, plan@.ids.len() as int), order(*dst) == plan@.orders.last(),
        in_bounds(src@, p@), saved(src@, plan@.ids, p@, ep),
    ensures position(names(plan@.ids, *dst), p@, q), in_bounds(*dst, q),
{
    proof { ordinal::precondition(*dst); }
    let r = header::position(dst, ep);
    proof {
        let ids = plan@.ids;
        let i = slot(ids, p@);
        let xs = serial(ids);
        restore_rank::same_rank(src@, ids, *dst, i);
        assert(xs[i] == NodeId(i as u64));
        assert(hit(*dst, xs, By::Ordinal(ep.0), i));
        match r {
            Ok(q) => {
                ordinal::opened(*dst, reindex(plan@), raw@, ep.0, Some(q.block));
                assert(q.block == xs[i]);
                assert(q.block.0 == i);
                crate::restore_width::endpoint(src@, plan@, raw@, *dst, p@, q);
                assert(names(ids, *dst)[q.block.0] == p@.block);
            },
            Err(_) => {
                ordinal::opened(*dst, reindex(plan@), raw@, ep.0, None);
                assert(false);
            },
        }
    }
    r.unwrap()
}

// Start where the editor has resolved its session handles. End at the
// validation performed by EditorEngine::new, before it seeds a replica.
pub(crate) fn roundtrip(src: &Document, span: BlockSpan)
    -> (r: Result<(Document, BlockSpan), &'static str>)
    requires storable(*src), in_bounds(*src, span.anchor), in_bounds(*src, span.focus),
        span.anchor.offset <= u32::MAX, span.focus.offset <= u32::MAX,
    ensures r.is_ok() ==> preserved(*src, span, r.unwrap().0, r.unwrap().1),
        r matches Err(e) ==> crate::field::capacity_error(e),
{
    proof { crate::restore_route::exists_plan(*src); }
    let ghost (plan, raw) = choose|plan: Plan, raw: Seq<u8>| #[trigger] describes(*src, plan, raw);
    let anchor = store(src, span.anchor, Ghost(plan), Ghost(raw));
    let focus = store(src, span.focus, Ghost(plan), Ghost(raw));
    let (a, f, dst) = crate::restore::draft(src, anchor, focus, Ghost(plan), Ghost(raw))?;
    proof {
        restore_reindex::restored(*src, plan, raw, dst);
        crate::restore_order::finish(*src, plan, raw);
        restore_equiv::finish(*src, plan.ids, dst);
    }
    let start = resolve(&dst, a, Ghost(*src), Ghost(span.anchor), Ghost(plan), Ghost(raw));
    let end = resolve(&dst, f, Ghost(*src), Ghost(span.focus), Ghost(plan), Ghost(raw));
    verify_sites(src, &dst, span.anchor, start, Ghost(plan), Ghost(raw));
    verify_sites(src, &dst, span.focus, end, Ghost(plan), Ghost(raw));
    let after = BlockSpan::new(start, end);
    proof {
        commit::unpack(after, start, end);
        validation::span_bounds(dst, after);
    }
    restore_span_order::verify(src, span, &dst, after, Ghost(plan), Ghost(raw));
    proof {
        assert(isomorphism(*src, dst, names(plan.ids, dst)));
        assert(preserved(*src, span, dst, after));
    }
    let valid = after.validate(&dst);
    assert(valid.is_ok());
    Ok((dst, after))
}
}
