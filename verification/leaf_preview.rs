use crate::{
    Affinity, BlockSpan, Document, Edit, EditError, NodeId, TextBlockPosition,
    command_input::StagedInput, cursor::pending_width, dispatch::ChangeSet, identity,
    leaf_effect::{added, edit, target}, remap::{Change, admissible, mappable, prefix},
    structural_batch::batch, structural_width::{budget, fits}, text_step::Prepared,
};
use vstd::prelude::*;

verus! {
// A point replacement in an empty text block consumes exactly one fresh ID.
pub(crate) open spec fn fresh(doc: Document, input: StagedInput) -> bool {
    &&& input.start == input.end && input.start.offset == 0 && input.text@.len() > 0
    &&& target(doc, input.start.block)
}

pub(crate) open spec fn insertion(block: NodeId, text: Seq<char>) -> Seq<Change> {
    seq![Change::Insert { block, offset: 0, len: text.len() as usize }]
}

pub(crate) open spec fn caret(block: NodeId, text: Seq<char>) -> BlockSpan {
    let p = TextBlockPosition { block, offset: text.len() as usize, affinity: Affinity::Upstream };
    BlockSpan { anchor: p, focus: p }
}

pub(crate) open spec fn result(
    doc: Document, input: StagedInput, now: Option<u128>, r: Result<Prepared, EditError>,
) -> bool {
    let body = input.text;
    let a = input.start;
    let b = input.end;
    let time = if input.typing { now } else { None };
    if fresh(doc, input) {
        r matches Ok(Prepared::Leaf(steps, changes)) && {
            let s = steps@[0];
            &&& steps@.len() == 1 && s.typing_at == time && s.splice.is_none()
            &&& added(doc, a.block, body, s.document)
            &&& crate::structural_batch::outcome(doc, seq![edit(doc, a.block, body)],
                Some((s.document, changes.records())))
            &&& changes.records() == insertion(a.block, body@)
            &&& s.after == caret(a.block, body@)
            &&& s.suffix == Some((b, s.after.focus))
        }
    } else {
        r matches Ok(Prepared::Inline { edits, cursor, affinity, typing_at }) && {
            &&& typing_at == time
            &&& cursor == (TextBlockPosition { affinity: Affinity::Downstream, ..a })
            &&& affinity == if body@.len() == 0 { a.affinity } else { Affinity::Upstream }
            &&& edits@.len() == (if a == b { 0int } else { 1int })
                + (if body@.len() == 0 { 0int } else { 1int })
            &&& a != b ==> edits@[0] == Edit::Delete(BlockSpan { anchor: a, focus: b })
            &&& body@.len() > 0 ==> edits@.last() == (Edit::InsertText { at: a, text: body })
        }
    }
}

pub(crate) proof fn ready(doc: Document, input: StagedInput, xs: Seq<Edit>)
    requires
        fresh(doc, input), fits(doc, input.text@.len()),
        xs == seq![edit(doc, input.start.block, input.text)],
    ensures batch(doc, xs), identity::permitted(doc, xs),
{
    reveal_with_fuel(budget, 2);
    assert(budget(xs, 0) == input.text@.len());
}

pub(crate) proof fn follow(cs: &ChangeSet, cursor: TextBlockPosition, text: Seq<char>)
    requires
        cursor.offset == 0, cursor.affinity == Affinity::Downstream,
        0 < text.len() <= usize::MAX, cs.records() == insertion(cursor.block, text),
    ensures
        admissible(cs.records(), cursor), mappable(cs.records(), cursor),
        prefix(cs.records(), cursor, cs.records().len() as int) ==
            (TextBlockPosition { offset: text.len() as usize, ..cursor }),
{
    crate::leaf_positions::point(cs.records(), cursor, cursor.block, text);
}

pub(crate) proof fn empty_bounds(doc: Document, span: BlockSpan)
    requires
        target(doc, span.focus.block), span.anchor.block == span.focus.block,
        span.focus.offset == 0, span.anchor.offset == 0,
    ensures crate::validation::valid_span(doc, span),
{
    let m = doc.arena.nodes@;
    reveal_with_fuel(pending_width, 2);
    assert(crate::cursor::subtree_width(m, span.focus.block) == 0);
    crate::validation::span_bounds(doc, span);
}
}
