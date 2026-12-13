use crate::{
    BlockSpan, Document, NodeId, NodeKind, TextBlockPosition,
    command_endpoints::ordered, command_input::{self, Intent, Plan, StagedInput},
    construction::paragraph, cursor::{pending_width, subtree_width}, kind,
    leaf_effect::{added, target}, leaf_preview::{empty_bounds, insertion},
    remap::Change, removals::live_block, shortcut_trigger::triggers,
    structural_width::fits, wrap::sound,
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

pub(crate) proof fn space(doc: Document, text: Seq<char>)
    requires sound(doc), empty(doc), text.len() <= usize::MAX,
    ensures fits(doc, text.len()), target(doc, NodeId(0)),
{
    let m = doc.arena.nodes@;
    reveal_with_fuel(pending_width, 2);
    assert(subtree_width(m, NodeId(0)) == 0);
    assert forall|b: NodeId| #[trigger] live_block(m, b) implies
        subtree_width(m, b) + text.len() <= usize::MAX by {
        assert(b == NodeId(0));
    }
}

// Specialize the arbitrary-block result to the tree expected by the first patch.
pub(crate) proof fn initial(
    doc: Document, body: String, after: Document, log: Seq<Change>,
)
    requires
        empty(doc), 0 < body@.len() <= usize::MAX,
        added(doc, NodeId(0), body, after), log == insertion(NodeId(0), body@),
    ensures paragraph(after, body@, log),
{
    assert(doc.arena.nodes@.contains_key(0));
    assert(after.arena.nodes@.dom() =~= set![0u64, 1u64]);
}

// A collapsed range cannot be wrapped as a link. A shortcut can still
// follow the plain insertion, so expose that decision to the caller.
pub(crate) fn route(
    doc: &Document, before: BlockSpan, span: BlockSpan, body: String, url: bool, intent: Intent,
) -> (input: StagedInput)
    requires
        target(*doc, span.focus.block), span.anchor.block == span.focus.block,
        span.anchor.offset == 0, span.focus.offset == 0, body@.len() > 0,
    ensures
        input.start == span.focus, input.end == span.focus, input.text == body,
        input.typing == (before == span), !input.link, input.shortcut == triggers(body@),
{
    proof { empty_bounds(*doc, span); }
    let plan = command_input::plan(doc, before, span, body, url, intent);
    proof {
        let p = choose|p: [TextBlockPosition; 2]| #[trigger] ordered(*doc, span, p)
            && command_input::decision(*doc, before, span, p, body, url, intent, plan);
        assert(p[0] == span.focus && p[1] == span.focus);
        assert(!command_input::single(*doc, p[0].block));
        assert(!crate::mixed::code_node(*doc, p[0].block));
        assert(plan matches Ok(Plan::Stage(_)));
    }
    match plan.unwrap() {
        Plan::Stage(input) => input,
        _ => unreachable!(),
    }
}
}
