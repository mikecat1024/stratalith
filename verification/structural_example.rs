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
    let result = Transaction::<H>::collect(edits).apply(&mut doc, None);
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
    let result = Transaction::<H>::collect(edits).apply(&mut doc, None);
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
    let result = Transaction::<H>::collect(edits).apply(doc, Some(span));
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

use crate::{cursor::subtree_width, forest::forest, offset::location, removals, text::recorded};

verus! {
spec fn one_insert() -> Seq<Change> {
    seq![Change::Insert { block: NodeId(0), offset: 0, len: 1 }]
}

spec fn start() -> TextBlockPosition {
    TextBlockPosition { block: NodeId(0), offset: 0, affinity: Affinity::Downstream }
}

proof fn insert_log(before: Seq<char>, after: Seq<char>, log: Seq<Change>)
    requires before.len() == 0, after.len() == 1, recorded(Some(start()), before, after, seq![], log),
    ensures log == one_insert(),
{
    let (p, s) = choose|p: usize, s: usize|
        #[trigger] crate::remap::common_ends(before, after, p as int, s as int)
        && log == crate::remap::replacement_records(seq![], start(), p,
            (before.len() - p) as usize, (after.len() - p) as usize, s);
}

spec fn saved(p: removals::Pending) -> bool {
    &&& p.starts@.contains_key(0) && p.starts@[0] == 0
    &&& p.snapshots@.len() == 1 && p.snapshots@[0].0 == NodeId(0)
    &&& p.snapshots@[0].1@.len() == 0
}

proof fn cut(a: Staged, b: Staged)
    requires crate::wrapping::clean(a), empty_paragraph(a.document, 0),
        a.document.arena.nodes@.dom() == set![0u64], changed(a, b, Edit::RemoveNode(NodeId(0))),
    ensures saved(b.removed_blocks), b.changes@.len() == 0,
        !b.document.arena.nodes@.contains_key(0),
{
    let m = a.document.arena.nodes@;
    let d = choose|d: Map<u64, nat>| #[trigger] forest(m, d);
    let id = NodeId(0);
    width(a.document, id);
    assert(b.changes@ == crate::offset::deletion_log(m, d, id, a.changes@));
    assert(crate::mutation::ready(a, 0));
    crate::node_capture::advance(a, b, Edit::RemoveNode(id), id);
    let p = b.removed_blocks;
    assert(p.starts@.contains_key(0));
    let (visits, stacks, choices) = choose|v: Seq<NodeId>, t: Seq<Seq<NodeId>>, c: Seq<bool>|
        #[trigger] crate::traversal::follows(m, id, v, t, c) && t.last().len() == 0
        && removals::captured(m, a.removed_blocks, p, v, 0);
    assert(crate::traversal::step(m, visits, stacks, choices, 0));
    assert(stacks[1].len() == 0);
    if visits.len() > 1 { assert(crate::traversal::step(m, visits, stacks, choices, 1)); }
    assert(visits =~= seq![id]);
    let keep = |x: NodeId| removals::live_block(m, x) && !a.removed_blocks.starts@.contains_key(x.0);
    Seq::<NodeId>::empty().lemma_filter_push(id, keep);
    assert(visits.filter(keep).len() == 1);
}

// Finalization drops the immediate insertion, then diffs the saved
// paragraph against the restored block. The caret must move just once.
proof fn finalized(doc: Document, p: removals::Pending, cs: Seq<Change>)
    requires saved(p), removals::live_block(doc.arena.nodes@, NodeId(0)),
        subtree_width(doc.arena.nodes@, NodeId(0)) == 1,
        removals::finalized(doc, p, one_insert(), cs),
    ensures cs == one_insert(),
{
    let m = doc.arena.nodes@;
    let rows = p.snapshots@;
    reveal_with_fuel(removals::retained, 2);
    let base = removals::retained(p.starts@, one_insert(), 1);
    assert(base == seq![]);
    let (at, u, v) = choose|at: Option<TextBlockPosition>, u: Seq<Seq<Change>>, v: Seq<Seq<Change>>|
        removals::chosen(m, doc.blocks@, at)
        && #[trigger] removals::batch(rows, m, at, base, u, v)
        && u.len() == rows.len() + 1 && cs == u.last() + v.last();
    let after = choose|s: String| #[trigger] removals::restored_text(m, NodeId(0), s)
        && recorded(Some(start()), rows[0].1@, s@, u[0], u[1]);
    insert_log(rows[0].1@, after@, u[1]);
    assert(cs =~= u[1]);
}
}

verus! {
proof fn recoded(
    a: Document, xs: Seq<Edit>, blank: String, text: String, result: Option<(Document, Seq<Change>)>,
)
    requires
        empty_paragraph(a, 0), a.arena.nodes@.dom() == set![0u64],
        blank@.len() == 0, text@.len() == 1, xs.len() == 3,
        xs[0] == Edit::RemoveNode(NodeId(0)),
        xs[1] == (Edit::InsertNode { id: NodeId(0), parent: None, index: 0,
            kind: NodeKind::CodeBlock(kind::CodeBlock { language: None, code: blank }) }),
        xs[2] == (Edit::ReplaceNodeText { node: NodeId(0), text }),
        outcome(a, xs, result),
    ensures result.is_some(), ({
        let (doc, cs) = result.unwrap();
        &&& available(doc) && cs == one_insert()
        &&& doc.arena.nodes@[0].kind matches NodeKind::CodeBlock(k) && k.code@ == text@
    }),
{
    let s = choose|s: Seq<Staged>| #[trigger] trace(a, xs, s, result);
    assert(s[0].document.arena.nodes@.contains_key(0));
    assert(permitted(s[0].document, xs[0]));
    assert(changed(s[0], s[1], xs[0]));
    cut(s[0], s[1]);
    assert(permitted(s[1].document, xs[1]));
    assert(changed(s[1], s[2], xs[1]));
    let m = s[2].document.arena.nodes@;
    let id = NodeId(0);
    assert(m.contains_key(0));
    assert(permitted(s[2].document, xs[2]));
    assert(changed(s[2], s[3], xs[2]));
    let d = choose|d: Map<u64, nat>| #[trigger] forest(m, d);
    assert(s[2].changes@ == crate::offset::insertion_log(m, d, id, s[1].changes@));
    let log = s[3].changes@;
    assert(log.skip(0) =~= log);
    assert(location(m, d, id) == Some(start()));
    assert(crate::trace::write_result(s[2].document, s[3].document, xs[2], Some(log)));
    insert_log(blank@, text@, log);
    let (doc, cs) = result.unwrap();
    assert(removals::live_block(doc.arena.nodes@, id));
    reveal_with_fuel(crate::cursor::pending_width, 2);
    finalized(doc, s[3].removed_blocks, cs);
}

fn replace_restored<H: EditHandler>(c: char) -> (out: (Document, BlockSpan))
    ensures
        sound(out.0), valid_span(out.0, out.1),
        out.0.arena.nodes@[0].kind matches NodeKind::CodeBlock(k) && k.code@ == seq![c],
        out.1.anchor == (TextBlockPosition { block: NodeId(0), offset: 0, affinity: Affinity::Upstream }),
        out.1.focus == (TextBlockPosition { block: NodeId(0), offset: 1, affinity: Affinity::Downstream }),
{
    let mut doc = paragraph::<H>();
    let ghost a = doc;
    let mut span = BlockSpan {
        anchor: TextBlockPosition { block: NodeId(0), offset: 0, affinity: Affinity::Upstream },
        focus: TextBlockPosition { block: NodeId(0), offset: 0, affinity: Affinity::Downstream },
    };
    let blank = String::new();
    let mut text = String::new();
    text.push(c);
    let edits = vec![
        Edit::RemoveNode(NodeId(0)),
        Edit::InsertNode { id: NodeId(0), parent: None, index: 0,
            kind: NodeKind::CodeBlock(kind::CodeBlock { language: None, code: blank }) },
        Edit::ReplaceNodeText { node: NodeId(0), text },
    ];
    let ghost xs = edits@;
    proof {
        reveal_with_fuel(budget, 4);
        width(a, NodeId(0));
        span_bounds(a, span);
        assert(valid_span(a, span));
        assert(budget(xs, 0) == 1);
        assert(identity::permitted(a, xs));
        assert(batch(a, xs));
    }
    let result = Transaction::<H>::collect(edits).apply(&mut doc, Some(&mut span));
    proof {
        if result.is_err() {
            if outcome(a, xs, None) { recoded(a, xs, blank, text, None); }
            let (b, cs) = choose|b: Document, cs: Seq<Change>|
                #[trigger] outcome(a, xs, Some((b, cs))) && !available(b);
            recoded(a, xs, blank, text, Some((b, cs)));
        }
        assert(result.is_ok());
        recoded(a, xs, blank, text, Some((doc, result.unwrap().records())));
        reveal_with_fuel(crate::remap::prefix, 2);
        assert(text@ =~= seq![c]);
    }
    (doc, span)
}
}
