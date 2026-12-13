use crate::{
    Affinity, BlockSpan, Document, ElementId, FIRST_TEXT, NodeId, NodeMap, OperationId, ROOT_PARAGRAPH,
    Selection, TextBlockPosition, anchor_capture, anchor_direct, anchor_side::Side,
    construction, endpoint::{Anchor, Endpoint, SessionId, Target},
    first_position::{available, bounds, document_bounds, inside, layout, target}, first_steps,
    first_tracked::within, forest::{edge, forest}, offset::{location, measurable},
    remap::Change, replica_write::Projection, resolve_choice::Point, resolve_scan::{correct, projection},
    session_selection::owned, text_reads::{self, Texts},
};
use vstd::prelude::*;

verus! {
pub(crate) open spec fn characters(id: OperationId, text: Seq<char>) -> Seq<ElementId> {
    Seq::new(text.len(), |i: int| ElementId { insertion: id, character: i as u32 })
}

pub(crate) open spec fn context(
    view: Projection, ids: NodeMap, texts: &Texts, id: OperationId, text: Seq<char>, show: bool,
) -> bool {
    &&& available(view, ids, text, show) && 0 < text.len() <= usize::MAX
    &&& text_reads::valid(texts)
    &&& show ==> texts@.contains_key(FIRST_TEXT)
        && texts@[FIRST_TEXT].visible_ids() == characters(id, text)
}

// The saved anchor is independent of the revision's local node bindings.
// In particular, hiding the text unbinds its leaf but keeps its character IDs.
pub(crate) open spec fn mark(a: Anchor, p: TextBlockPosition, id: OperationId, text: Seq<char>, show: bool) -> bool {
    &&& a.block == ROOT_PARAGRAPH
    &&& match a.target {
        Target::Boundary { node, .. } => !show && node == ROOT_PARAGRAPH,
        Target::Character { node, id: ch, side, at_edge } => {
            show && node == FIRST_TEXT
                && anchor_direct::scalar(characters(id, text), ch, side, at_edge, p.offset as int)
        },
    }
}

pub(crate) open spec fn saved(
    s: Selection, session: SessionId, span: BlockSpan, id: OperationId, text: Seq<char>, show: bool,
) -> bool {
    &&& within(span, text, show) && owned(s, session)
    &&& s.anchor.affinity == span.anchor.affinity && s.focus.affinity == span.focus.affinity
    &&& mark(s.anchor.anchor, span.anchor, id, text, show)
    &&& mark(s.focus.anchor, span.focus, id, text, show)
}

// Capturing needs only the current tree and its own live bindings. A preview
// has these before its IDs are registered in the published projection.
spec fn input(
    doc: Document, ids: NodeMap, texts: &Texts, id: OperationId, text: Seq<char>, show: bool,
) -> bool {
    &&& layout(doc, text, show) && 0 < text.len() <= usize::MAX
    &&& ids.valid() && ids.covers(doc) && ids.key(NodeId(0)) == Some(ROOT_PARAGRAPH)
    &&& text_reads::valid(texts)
    &&& show ==> ids.key(NodeId(1)) == Some(FIRST_TEXT) && texts@.contains_key(FIRST_TEXT)
        && texts@[FIRST_TEXT].visible_ids() == characters(id, text)
}

proof fn prepare(
    doc: Document, ids: NodeMap, texts: &Texts, id: OperationId, text: Seq<char>,
    show: bool, p: TextBlockPosition,
)
    requires input(doc, ids, texts, id, text, show), inside(p, text, show),
    ensures anchor_capture::ready(doc, ids, texts, p),
{
    document_bounds(doc, text, show, p);
    assert forall|q: Point| #[trigger] correct(doc, p, q)
        && crate::anchor_side::replicated(doc.arena.nodes@[q.0.0].kind)
        implies crate::cursor::node_width(doc.arena.nodes@[q.0.0].kind)
            == anchor_capture::width(texts, ids.key(q.0).unwrap()) by {
        target(p, text, show, projection(doc, p.block), q);
        assert(show);
    }
}

proof fn remember(
    doc: Document, ids: NodeMap, texts: &Texts, id: OperationId, text: Seq<char>,
    show: bool, p: TextBlockPosition, a: Anchor,
)
    requires
        input(doc, ids, texts, id, text, show), inside(p, text, show),
        anchor_capture::stored(doc, ids, texts, p, a),
    ensures mark(a, p, id, text, show),
{
    document_bounds(doc, text, show, p);
    let q = choose|q: Point| #[trigger] correct(doc, p, q)
        && anchor_capture::bound(doc, ids, texts, p, q, a);
    target(p, text, show, projection(doc, p.block), q);
    if let Target::Character { node, id: ch, side, at_edge } = a.target {
        assert(show && node == FIRST_TEXT);
        let xs = texts@[node].visible_ids();
        let i = choose|i: int| 0 <= i < xs.len() && #[trigger] xs[i] == ch
            && i + (if side == Side::After { 1int } else { 0int }) == q.1;
        assert(xs[i] == ch);
        assert(anchor_direct::scalar(xs, ch, side, at_edge, p.offset as int));
    } else {
        assert(!show);
    }
}

fn endpoint(
    doc: &Document, ids: &NodeMap, texts: &Texts, p: TextBlockPosition,
    Ghost(id): Ghost<OperationId>, Ghost(text): Ghost<Seq<char>>, Ghost(show): Ghost<bool>,
) -> (a: Anchor)
    requires input(*doc, *ids, texts, id, text, show), inside(p, text, show),
    ensures mark(a, p, id, text, show),
{
    proof { prepare(*doc, *ids, texts, id, text, show, p); }
    let a = anchor_capture::capture(doc, ids, texts, p);
    proof { remember(*doc, *ids, texts, id, text, show, p, a); }
    a
}

fn capture_document(
    doc: &Document, ids: &NodeMap, texts: &Texts, session: SessionId, span: BlockSpan,
    Ghost(id): Ghost<OperationId>, Ghost(text): Ghost<Seq<char>>, Ghost(show): Ghost<bool>,
) -> (s: Selection)
    requires input(*doc, *ids, texts, id, text, show), within(span, text, show),
    ensures saved(s, session, span, id, text, show),
{
    let body: Ghost<Seq<char>> = Ghost(text);
    let make = |p: TextBlockPosition| -> (a: Anchor)
        requires inside(p, body@, show),
        ensures mark(a, p, id, body@, show),
    {
        endpoint(doc, ids, texts, p, Ghost(id), body, Ghost(show))
    };
    Selection::capture(session, span, make)
}

pub(crate) fn capture(
    view: &Projection, ids: &NodeMap, texts: &Texts, session: SessionId, span: BlockSpan,
    Ghost(id): Ghost<OperationId>, Ghost(text): Ghost<Seq<char>>, Ghost(show): Ghost<bool>,
) -> (s: Selection)
    requires context(*view, *ids, texts, id, text, show), within(span, text, show),
    ensures saved(s, session, span, id, text, show),
{
    capture_document(&view.document, ids, texts, session, span, Ghost(id), Ghost(text), Ghost(show))
}

pub(crate) fn capture_preview(
    doc: &Document, ids: &NodeMap, texts: &Texts, session: SessionId, span: BlockSpan,
    Ghost(id): Ghost<OperationId>, Ghost(text): Ghost<Seq<char>>,
) -> (s: Selection)
    requires
        exists|log: Seq<Change>| #[trigger] construction::paragraph(*doc, text, log),
        ids.valid(), ids.covers(*doc), first_steps::bindings(*ids, true),
        0 < text.len() <= usize::MAX, text_reads::valid(texts),
        texts@.contains_key(FIRST_TEXT), texts@[FIRST_TEXT].visible_ids() == characters(id, text),
        within(span, text, true),
    ensures saved(s, session, span, id, text, true),
{
    proof {
        let log = choose|log: Seq<Change>| #[trigger] construction::paragraph(*doc, text, log);
        assert(log == crate::first_applied::changes(doc.arena.nodes@[1].kind));
    }
    capture_document(doc, ids, texts, session, span, Ghost(id), Ghost(text), Ghost(true))
}

proof fn find(
    view: Projection, ids: NodeMap, texts: &Texts, id: OperationId, text: Seq<char>,
    show: bool, p: TextBlockPosition, a: Anchor,
)
    requires
        context(view, ids, texts, id, text, show), inside(p, text, show),
        mark(a, p, id, text, show),
    ensures anchor_direct::located(view.document, ids, texts, a.target, (p.block, p.offset)),
{
    bounds(view, ids, text, show, p);
    if show {
        let m = view.document.arena.nodes@;
        let d = choose|d: Map<u64, nat>| #[trigger] forest(m, d);
        assert(edge(m, 0, NodeId(1), d));
        reveal_with_fuel(crate::ancestor::nearest, 2);
        reveal_with_fuel(crate::cursor::pending_offset, 2);
        assert(crate::traversal::advance(m, seq![NodeId(0)], true) =~= seq![NodeId(1)]);
        assert(location(m, d, NodeId(1)) == Some(TextBlockPosition {
            block: NodeId(0), offset: 0, affinity: Affinity::Downstream,
        }));
        assert(measurable(m, d, NodeId(1)));
    }
}

pub(crate) fn resolve(
    view: &Projection, ids: &NodeMap, texts: &Texts, session: SessionId, s: Selection,
    Ghost(span): Ghost<BlockSpan>, Ghost(id): Ghost<OperationId>, Ghost(text): Ghost<Seq<char>>,
    Ghost(show): Ghost<bool>,
) -> (out: BlockSpan)
    requires context(*view, *ids, texts, id, text, show), saved(s, session, span, id, text, show),
    ensures out == span,
{
    proof {
        find(*view, *ids, texts, id, text, show, span.anchor, s.anchor.anchor);
        find(*view, *ids, texts, id, text, show, span.focus, s.focus.anchor);
        bounds(*view, *ids, text, show, span.anchor);
    }
    let read = |e: Endpoint| -> (r: (NodeId, usize))
        requires e == s.anchor || e == s.focus,
        ensures
            e == s.anchor ==> r == (span.anchor.block, span.anchor.offset),
            e == s.focus ==> r == (span.focus.block, span.focus.offset),
    {
        anchor_direct::read(&view.document, ids, texts, e.anchor.target).unwrap()
    };
    s.resolve(session, read).unwrap()
}
}
