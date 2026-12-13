use crate::{
    Affinity, BlockSpan, Document, Edit, NodeId, NodeKind, TextBlockPosition,
    command_endpoints::ordered, command_input::{self, Intent, Plan, StagedInput},
    construction::paragraph, first_position::document_bounds, shortcut_trigger::triggers,
    cursor::{pending_width, subtree_width}, dispatch::{ChangeSet, Transaction}, empty_text,
    first_applied::{changes, insertion}, first_steps::change, first_tracked::within,
    forest::{edge, forest}, identity, kind, mutation::{changed, permitted},
    offset::{insertion_log, location}, remap::Change, removals::live_block,
    structural_batch::{batch, outcome, trace}, structural_width::{budget, fits},
    tree::Staged, wrap::{EditHandler, sound},
};
use vstd::prelude::*;

verus! {
pub(crate) open spec fn empty(doc: Document) -> bool {
    let m = doc.arena.nodes@;
    &&& doc.blocks@ == seq![NodeId(0)] && doc.arena.next_id == 1
    &&& m.dom() == set![0u64] && m[0].id == NodeId(0)
    &&& m[0].kind == NodeKind::Paragraph(kind::Paragraph)
    &&& m[0].parent.is_none() && m[0].children@.len() == 0
}

proof fn ready(doc: Document, xs: Seq<Edit>, body: String)
    requires
        sound(doc), empty(doc), body@.len() <= usize::MAX,
        xs == seq![insertion(NodeKind::Text(kind::Text(body)))],
    ensures batch(doc, xs), identity::permitted(doc, xs),
{
    let m = doc.arena.nodes@;
    reveal_with_fuel(budget, 2);
    assert(budget(xs, 0) == body@.len());
    assert(m.dom().len() == 1);
    reveal_with_fuel(pending_width, 2);
    assert(subtree_width(m, NodeId(0)) == 0);
    assert forall|b: NodeId| #[trigger] live_block(m, b) implies
        subtree_width(m, b) + body@.len() <= usize::MAX by {
        assert(b == NodeId(0));
    }
    assert(fits(doc, body@.len()));
}

// The preview has its own allocator and no shared bindings. Its single
// structural edit places the leaf at the start of the existing paragraph.
proof fn populated(doc: Document, xs: Seq<Edit>, body: String, out: Option<(Document, Seq<Change>)>)
    requires
        empty(doc), 0 < body@.len() <= usize::MAX,
        xs == seq![insertion(NodeKind::Text(kind::Text(body)))],
        outcome(doc, xs, out),
    ensures
        out.is_some(), paragraph(out.unwrap().0, body@, out.unwrap().1),
        out.unwrap().1 == changes(NodeKind::Text(kind::Text(body))),
{
    let ss = choose|ss: Seq<Staged>| #[trigger] trace(doc, xs, ss, out);
    let m = ss[0].document.arena.nodes@;
    assert(m.contains_key(0) && !m.contains_key(1));
    assert(permitted(ss[0].document, xs[0]));
    if out.is_none() {
        assert(ss.last() == ss[0]);
        assert(false);
    }
    assert(changed(ss[0], ss[1], xs[0]));
    let (after, log) = out.unwrap();
    let n = after.arena.nodes@;
    assert(after.arena.next_id == 2);
    assert(n.dom() =~= set![0u64, 1u64]);
    assert(n[0].children@ =~= seq![NodeId(1)]);
    let d = choose|d: Map<u64, nat>| #[trigger] forest(n, d);
    assert(ss[1].changes@ == insertion_log(n, d, NodeId(1), ss[0].changes@));
    assert(edge(n, 0, NodeId(1), d));
    reveal_with_fuel(crate::ancestor::nearest, 2);
    reveal_with_fuel(crate::cursor::pending_offset, 2);
    assert(crate::traversal::advance(n, seq![NodeId(0)], true) =~= seq![NodeId(1)]);
    assert(location(n, d, NodeId(1)) == Some(TextBlockPosition {
        block: NodeId(0), offset: 0, affinity: Affinity::Downstream,
    }));
    assert(log =~= changes(NodeKind::Text(kind::Text(body))));
}

// A collapsed range cannot be wrapped as a link. A shortcut can still
// follow the plain insertion, so expose that decision to the caller.
pub(crate) fn route(
    doc: &Document, before: BlockSpan, body: String, url: bool, intent: Intent,
) -> (input: StagedInput)
    requires
        empty(*doc), sound(*doc), within(before, body@, false), 0 < body@.len() <= usize::MAX,
    ensures
        input.start == before.focus, input.end == before.focus, input.text == body,
        input.typing, !input.link, input.shortcut == triggers(body@),
{
    proof {
        document_bounds(*doc, body@, false, before.anchor);
        document_bounds(*doc, body@, false, before.focus);
        crate::validation::span_bounds(*doc, before);
    }
    let plan = command_input::plan(doc, before, before, body, url, intent);
    proof {
        let p = choose|p: [TextBlockPosition; 2]| #[trigger] ordered(*doc, before, p)
            && command_input::decision(*doc, before, before, p, body, url, intent, plan);
        assert(p[0] == before.focus && p[1] == before.focus);
        assert(!command_input::single(*doc, p[0].block));
        assert(!crate::mixed::code_node(*doc, p[0].block));
        assert(plan matches Ok(Plan::Stage(_)));
    }
    match plan.unwrap() {
        Plan::Stage(input) => input,
        _ => unreachable!(),
    }
}

pub(crate) fn stage<H: EditHandler>(doc: &Document, input: StagedInput)
    -> (r: (Document, ChangeSet))
    requires
        empty(*doc), sound(*doc), input.start == input.end,
        input.start.block == NodeId(0), input.start.offset == 0, 0 < input.text@.len() <= usize::MAX,
    ensures
        sound(r.0), paragraph(r.0, input.text@, r.1.records()),
        change(Ok(Some(r.1)), input.text@, false, true),
{
    let body = input.text;
    let edits = empty_text::edits(doc, input.start, input.end, body);
    let ghost xs = edits@;
    proof {
        assert(empty_text::child(*doc, input.start.block) == Some(NodeId(1)));
        assert(xs == seq![insertion(NodeKind::Text(kind::Text(body)))]);
        ready(*doc, xs, body);
    }
    let splice = empty_text::splice_text(&edits);
    assert(splice.is_none());
    let request = Transaction::<H>::collect(edits);
    assert(request.input() == xs);
    let result = request.stage(doc);
    proof {
        let out = if result.is_ok() { Some((result.unwrap().0, result.unwrap().1.records())) }
            else { None };
        populated(*doc, xs, body, out);
        assert(result.is_ok());
    }
    result.unwrap()
}
}
