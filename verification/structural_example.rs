use crate::{
    Affinity, BlockSpan, Document, Edit, NodeId, NodeKind, TextBlockPosition,
    destination::available, dispatch::{ChangeSet, Transaction}, identity, kind, mixed::origin,
    mutation::{changed, effect, permitted}, remap::Change,
    structural_batch::{batch, outcome, trace}, structural_width::{budget, fits},
    tree::Staged, validation::{span_bounds, valid_span}, wrap::{EditHandler, sound},
};
use vstd::prelude::*;

verus! {
// A single rejected edit can only fail in the initial staged copy.
proof fn single(a: Document, xs: Seq<Edit>, result: Option<(Document, Seq<Change>)>) -> (start: Staged)
    requires xs.len() == 1, outcome(a, xs, result),
    ensures
        origin(a, start), result.is_some() == permitted(start.document, xs[0]),
        result.is_some() ==> exists|cs: Seq<Change>| #[trigger] effect(
            start.document, result.unwrap().0, xs[0], start.changes@, cs),
{
    let states = choose|states: Seq<Staged>| #[trigger] trace(a, xs, states, result);
    if let Some((b, _)) = result {
        assert(changed(states[0], states[1], xs[0]));
        assert(effect(states[0].document, b, xs[0], states[0].changes@, states[1].changes@));
    } else {
        assert(states.last() == states[0]);
    }
    states[0]
}

fn paragraph<H: EditHandler>() -> (doc: Document)
    ensures
        sound(doc), fits(doc, 0), doc.arena.next_id == 1,
        doc.blocks@ == seq![NodeId(0)], doc.arena.nodes@.dom() == set![0u64],
        doc.arena.nodes@[0].id == NodeId(0),
        doc.arena.nodes@[0].kind == NodeKind::Paragraph(kind::Paragraph),
        doc.arena.nodes@[0].parent.is_none(), doc.arena.nodes@[0].children@.len() == 0,
{
    let mut doc = crate::tree::empty();
    let ghost a = doc;
    let edits = vec![Edit::InsertNode {
        id: NodeId(0), parent: None, index: 0, kind: NodeKind::Paragraph(kind::Paragraph),
    }];
    let ghost xs = edits@;
    proof {
        reveal_with_fuel(budget, 2);
        assert(crate::forest::forest(a.arena.nodes@, Map::empty()));
        assert(budget(xs, 0) == 0);
        assert(identity::permitted(a, xs));
        assert(batch(a, xs));
    }
    let result = Transaction { edits }.apply_with::<H>(&mut doc, None);
    proof {
        let out = if result.is_ok() { Some((doc, result.unwrap().records())) } else { None };
        let start = single(a, xs, out);
        assert(!start.document.arena.nodes@.contains_key(0));
        assert(permitted(start.document, xs[0]));
        assert(result.is_ok());
        assert(doc.blocks@ =~= seq![NodeId(0)]);
        assert(doc.arena.nodes@.dom() =~= set![0u64]);
        crate::structural_batch::remaining(a, doc, xs, result.unwrap().records(), 0);
    }
    doc
}

fn remove<H: EditHandler>() -> (doc: Document)
    ensures
        sound(doc), doc.arena.next_id == 1,
        doc.blocks@.len() == 0, doc.arena.nodes@ == Map::empty(),
{
    let mut doc = paragraph::<H>();
    let ghost a = doc;
    let edits = vec![Edit::RemoveNode(NodeId(0))];
    let ghost xs = edits@;
    proof {
        reveal_with_fuel(budget, 2);
        assert(budget(xs, 0) == 0);
        assert(identity::permitted(a, xs));
        assert(batch(a, xs));
    }
    let result = Transaction { edits }.apply_with::<H>(&mut doc, None);
    proof {
        let out = if result.is_ok() { Some((doc, result.unwrap().records())) } else { None };
        let start = single(a, xs, out);
        assert(start.document.arena.nodes@.contains_key(0));
        assert(permitted(start.document, xs[0]));
        assert(result.is_ok());
        assert(!doc.arena.nodes@.contains_key(0));
        assert(doc.arena.nodes@ =~= Map::empty());
    }
    doc
}
}

verus! {
spec fn empty_paragraph(d: Document, id: u64) -> bool {
    let m = d.arena.nodes@;
    &&& m.contains_key(id)
    &&& m[id].kind == NodeKind::Paragraph(kind::Paragraph)
    &&& m[id].parent.is_none() && m[id].children@.len() == 0
}

proof fn width(d: Document, id: NodeId)
    requires empty_paragraph(d, id.0),
    ensures crate::cursor::subtree_width(d.arena.nodes@, id) == 0,
{
    reveal_with_fuel(crate::cursor::pending_width, 2);
}

// Removing the first of one or two paragraphs leaves a destination
// exactly when the second one was present before staging.
proof fn destination_after_cut(a: Document, xs: Seq<Edit>, b: Document, cs: Seq<Change>)
    requires outcome(a, xs, Some((b, cs))), xs == seq![Edit::RemoveNode(NodeId(0))],
        empty_paragraph(a, 0),
        forall|k: u64| #[trigger] a.arena.nodes@.contains_key(k) ==> k == 0 || k == 1,
        a.arena.nodes@.contains_key(1) ==> empty_paragraph(a, 1),
    ensures available(b) == a.arena.nodes@.contains_key(1),
        !b.arena.nodes@.contains_key(0),
        a.arena.nodes@.contains_key(1) ==> empty_paragraph(b, 1),
        forall|k: u64| #[trigger] b.arena.nodes@.contains_key(k) ==> k == 1,
{
    let s = single(a, xs, Some((b, cs)));
    let m = s.document.arena.nodes@;
    let n = b.arena.nodes@;
    assert(m.contains_key(0));
    assert(crate::cut_width::ordered(m, n, NodeId(0)));
    assert(!n.contains_key(0));
    assert forall|k: u64| #[trigger] n.contains_key(k) implies k == 1 by {
        assert(a.arena.nodes@.contains_key(k));
    }
    if a.arena.nodes@.contains_key(1) {
        assert(m.contains_key(1));
        assert(n.contains_key(1));
        assert(n[1] == m[1]);
        assert(crate::removals::live_block(n, NodeId(1)));
    } else if available(b) {
        let id = choose|id: NodeId| #[trigger] crate::removals::live_block(n, id);
        assert(n.contains_key(id.0));
    }
}

fn remove_selected<H: EditHandler>(doc: &mut Document, span: &mut BlockSpan)
    -> (r: Result<ChangeSet, H::Error>)
    requires
        sound(*old(doc)), empty_paragraph(*old(doc), 0),
        forall|k: u64| #[trigger] old(doc).arena.nodes@.contains_key(k) ==> k == 0 || k == 1,
        old(doc).arena.nodes@.contains_key(1) ==> empty_paragraph(*old(doc), 1),
        old(doc).arena.nodes@.contains_key(old(span).anchor.block.0), old(span).anchor.offset == 0,
        old(doc).arena.nodes@.contains_key(old(span).focus.block.0), old(span).focus.offset == 0,
    ensures
        r.is_ok() == old(doc).arena.nodes@.contains_key(1),
        r.is_err() ==> *final(doc) == *old(doc) && *final(span) == *old(span),
        r.is_ok() ==> {
            &&& sound(*final(doc)) && !final(doc).arena.nodes@.contains_key(0)
            &&& empty_paragraph(*final(doc), 1) && valid_span(*final(doc), *final(span))
            &&& final(span).anchor.block == NodeId(1) && final(span).anchor.offset == 0
            &&& final(span).focus.block == NodeId(1) && final(span).focus.offset == 0
            &&& final(span).anchor.affinity == old(span).anchor.affinity
            &&& final(span).focus.affinity == old(span).focus.affinity
        },
{
    let edits = vec![Edit::RemoveNode(NodeId(0))];
    let ghost xs = edits@;
    let ghost a = *doc;
    let ghost before = *span;
    proof {
        reveal_with_fuel(budget, 2);
        width(a, NodeId(0));
        if a.arena.nodes@.contains_key(1) { width(a, NodeId(1)); }
        span_bounds(a, before);
        assert(valid_span(a, before));
        assert(budget(xs, 0) == 0);
        assert(identity::permitted(a, xs));
        assert(batch(a, xs));
    }
    let result = Transaction { edits }.apply_with::<H>(doc, Some(span));
    proof {
        assert(xs =~= seq![Edit::RemoveNode(NodeId(0))]);
        if result.is_ok() {
            destination_after_cut(a, xs, *doc, result.unwrap().records());
            width(*doc, NodeId(1));
            span_bounds(*doc, *span);
        } else {
            if outcome(a, xs, None) {
                let s = single(a, xs, None);
                assert(s.document.arena.nodes@.contains_key(0));
                assert(permitted(s.document, xs[0]));
            }
            let (b, cs) = choose|b: Document, cs: Seq<Change>|
                #[trigger] outcome(a, xs, Some((b, cs))) && !available(b);
            destination_after_cut(a, xs, b, cs);
        }
    }
    result
}

// Retry after adding an empty paragraph. Either endpoint can be the
// one that loses its block, with independent affinities at the same offset.
fn retry<H: EditHandler>(backward: bool, anchor: Affinity, focus: Affinity)
    -> (out: (Document, BlockSpan))
    ensures sound(out.0), !out.0.arena.nodes@.contains_key(0), empty_paragraph(out.0, 1),
        out.1.anchor == (TextBlockPosition { block: NodeId(1), offset: 0, affinity: anchor }),
        out.1.focus == (TextBlockPosition { block: NodeId(1), offset: 0, affinity: focus }),
{
    let mut doc = paragraph::<H>();
    let ghost original = doc;
    let mut span = BlockSpan {
        anchor: TextBlockPosition { block: NodeId(0), offset: 0, affinity: anchor },
        focus: TextBlockPosition { block: NodeId(0), offset: 0, affinity: focus },
    };
    let ghost before = span;
    let first = remove_selected::<H>(&mut doc, &mut span);
    assert(first.is_err() && doc == original && span == before);
    let next = doc.insert_fresh(None, 1, NodeKind::Paragraph(kind::Paragraph)).unwrap();
    assert(next == NodeId(1));
    if backward { span.anchor.block = next; } else { span.focus.block = next; }
    let second = remove_selected::<H>(&mut doc, &mut span);
    assert(second.is_ok());
    (doc, span)
}
}
