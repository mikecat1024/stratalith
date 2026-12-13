use crate::{
    Affinity, Document, NodeId, NodeKind, NodeMap, NodePosition, PositionError, TextBlockPosition,
    ancestor::is_block, cursor::{node_width, pending_width, subtree_width}, first_steps::valid,
    replica_write::Projection, resolve::point, resolve_choice::{self, Point, Site, accepts, first},
    resolve_pair::roundtrip, resolve_scan::{correct, projection, sites}, traversal::advance,
    validation::{endpoint_result, measurable}, wrap::sound, wrapping::in_bounds,
};
use vstd::prelude::*;

verus! {
pub(crate) open spec fn inside(p: TextBlockPosition, text: Seq<char>, show: bool) -> bool {
    p.block == NodeId(0) && p.offset <= (if show { text.len() } else { 0nat })
}

pub(crate) open spec fn checked(
    p: TextBlockPosition, text: Seq<char>, show: bool,
) -> Result<(), PositionError> {
    if p.block == NodeId(0) {
        let len = if show { text.len() } else { 0nat };
        if p.offset <= len { Ok(()) }
        else { Err(PositionError::OffsetOutOfBounds { offset: p.offset, len: len as usize }) }
    } else if show && p.block == NodeId(1) {
        Err(PositionError::NotTextBlock(p.block))
    } else {
        Err(PositionError::NodeNotFound(p.block))
    }
}

// Before the first insertion the projection has no key for a text leaf.
// The paragraph and its coordinate system are already available.
pub(crate) open spec fn available(view: Projection, ids: NodeMap, text: Seq<char>, show: bool) -> bool {
    let state = crate::projection_trace::state(view);
    valid(view, ids, text, true, show) || {
        &&& !show && crate::diff_witness::published(view, crate::ROOT_PARAGRAPH)
        &&& view.can_stage() && crate::projection_trace::consistent(state)
        &&& crate::visible_install::aligned(state, ids)
        &&& ids.key(NodeId(0)) == Some(crate::ROOT_PARAGRAPH)
        &&& ids.back(crate::ROOT_PARAGRAPH) == Some(NodeId(0))
    }
}

// A staged paragraph has the same coordinates before it has a projection.
pub(crate) open spec fn layout(doc: Document, text: Seq<char>, show: bool) -> bool {
    let m = doc.arena.nodes@;
    if show {
        crate::construction::paragraph(doc, text, crate::first_applied::changes(m[1].kind))
    } else {
        &&& sound(doc) && m.dom() == set![0u64]
        &&& m[0].kind == NodeKind::Paragraph(crate::kind::Paragraph) && m[0].children@.len() == 0
    }
}

pub(crate) proof fn document_bounds(doc: Document, text: Seq<char>, show: bool, p: TextBlockPosition)
    requires layout(doc, text, show), 0 < text.len() <= usize::MAX,
    ensures
        sound(doc), measurable(doc, p),
        in_bounds(doc, p) == inside(p, text, show),
        endpoint_result(doc, p) == checked(p, text, show),
        checked(p, text, show).is_ok() == inside(p, text, show),
        subtree_width(doc.arena.nodes@, NodeId(0)) == if show { text.len() } else { 0nat },
        projection(doc, NodeId(0)) == if show {
            seq![(NodeId(1), 0nat, text.len())]
        } else { seq![] },
{
    let m = doc.arena.nodes@;
    let root = NodeId(0);
    reveal_with_fuel(pending_width, 3);
    reveal_with_fuel(sites, 3);
    if show {
        assert(m.dom().len() == 2);
        assert(advance(m, seq![root], true) =~= seq![NodeId(1)]);
        assert(node_width(m[1].kind) == text.len());
        assert(subtree_width(m, root) == text.len());
        assert(projection(doc, root) =~= seq![(NodeId(1), 0nat, text.len())]);
    } else {
        assert(m.dom().len() == 1);
        assert(subtree_width(m, root) == 0);
        assert(projection(doc, root) =~= Seq::<Site>::empty());
    }
    if p.block == root {
        assert(m.contains_key(0) && is_block(m[0].kind));
    } else if show && p.block == NodeId(1) {
        assert(m.contains_key(1) && !is_block(m[1].kind));
    } else {
        assert(!m.contains_key(p.block.0));
    }
}

pub(crate) proof fn bounds(
    view: Projection, ids: NodeMap, text: Seq<char>, show: bool, p: TextBlockPosition,
)
    requires available(view, ids, text, show), 0 < text.len() <= usize::MAX,
    ensures
        sound(view.document), measurable(view.document, p),
        in_bounds(view.document, p) == inside(p, text, show),
        endpoint_result(view.document, p) == checked(p, text, show),
        checked(p, text, show).is_ok() == inside(p, text, show),
        subtree_width(view.document.arena.nodes@, NodeId(0)) == if show { text.len() } else { 0nat },
        projection(view.document, NodeId(0)) == if show {
            seq![(NodeId(1), 0nat, text.len())]
        } else { seq![] },
{
    document_bounds(view.document, text, show, p);
}

pub(crate) proof fn target(
    p: TextBlockPosition, text: Seq<char>, show: bool, xs: Seq<Site>, q: Point,
)
    requires
        inside(p, text, show),
        xs == if show { seq![(NodeId(1), 0nat, text.len())] } else { seq![] },
        resolve_choice::selected(p, xs, (p.block, 0), q),
    ensures q == (if show { NodeId(1) } else { NodeId(0) }, p.offset as nat),
{
    let i = choose|i: int| #[trigger] first(p, xs, i)
        && resolve_choice::point(p, xs, (p.block, 0), i) == q;
    if !show {
        assert(xs.len() == 0 && p.offset == 0);
    } else if i < xs.len() {
        assert(i == 0);
    } else {
        // At the downstream end the scan falls back to the last site.
        assert(i == 1 && !accepts(p, xs[0]));
        assert(p.offset == text.len());
        assert(xs.last() == xs[0]);
    }
}

pub(crate) fn resolve(
    view: &Projection, ids: &NodeMap, Ghost(text): Ghost<Seq<char>>, Ghost(show): Ghost<bool>,
    p: TextBlockPosition,
) -> (r: Result<(NodePosition, TextBlockPosition), PositionError>)
    requires valid(*view, *ids, text, true, show), 0 < text.len() <= usize::MAX,
    ensures
        r.is_ok() == inside(p, text, show),
        r.is_ok() == in_bounds(view.document, p),
        r matches Err(e) ==> checked(p, text, show) == Err(e)
            && endpoint_result(view.document, p) == Err(e),
        r.is_ok() ==> {
            let (q, start) = r.unwrap();
            &&& correct(view.document, p, point(q))
            &&& point(q) == (if show { NodeId(1) } else { NodeId(0) }, p.offset as nat)
            &&& start.block == p.block && start.affinity == Affinity::Downstream
            &&& start.offset == 0 && start.offset + point(q).1 == p.offset
        },
{
    proof { bounds(*view, *ids, text, show, p); }
    let result = roundtrip(&view.document, p);
    proof {
        if result.is_ok() {
            target(p, text, show, projection(view.document, p.block), point(result.unwrap().0));
        }
    }
    result
}
}
