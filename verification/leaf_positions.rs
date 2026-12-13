use crate::{
    Affinity, BlockSpan, Document, NodeId, TextBlockPosition,
    cursor::{pending_width, subtree_width}, dispatch::ChangeSet, leaf_effect::{edit, target},
    leaf_preview::{caret, empty_bounds, insertion}, remap::{Change, admissible, mappable, prefix, valid},
    structural_batch::{batch, outcome}, structural_positions::position,
    structural_width::{budget, fits}, validation::{span_bounds, valid_span}, wrapping::in_bounds,
};
use vstd::prelude::*;

verus! {
// A saved downstream position follows the new text. The command's own
// post-insertion caret can independently choose a different affinity.
pub(crate) open spec fn endpoint(
    p: TextBlockPosition, block: NodeId, text: Seq<char>,
) -> TextBlockPosition {
    if p.block == block && p.affinity == Affinity::Downstream {
        TextBlockPosition { offset: text.len() as usize, ..p }
    } else { p }
}

pub(crate) open spec fn mapped(span: BlockSpan, block: NodeId, text: Seq<char>) -> BlockSpan {
    BlockSpan {
        anchor: endpoint(span.anchor, block, text),
        focus: endpoint(span.focus, block, text),
    }
}

pub(crate) proof fn boundary(doc: Document, p: TextBlockPosition)
    requires target(doc, p.block),
    ensures in_bounds(doc, p) == (p.offset == 0),
{
    if p.offset == 0 {
        let span = BlockSpan { anchor: p, focus: p };
        empty_bounds(doc, span);
        span_bounds(doc, span);
    } else {
        reveal_with_fuel(pending_width, 2);
        assert(subtree_width(doc.arena.nodes@, p.block) == 0);
    }
}

pub(crate) proof fn point(log: Seq<Change>, p: TextBlockPosition, block: NodeId, text: Seq<char>)
    requires
        log == insertion(block, text), 0 < text.len() <= usize::MAX,
        p.block == block ==> p.offset == 0,
    ensures
        mappable(log, p), admissible(log, p),
        prefix(log, p, log.len() as int) == endpoint(p, block, text),
{
    assert(valid(p, log[0]));
    assert forall|i: int| 0 <= i < log.len() implies #[trigger] valid(prefix(log, p, i), log[i]) by {
        assert(i == 0 && prefix(log, p, i) == p);
    }
    reveal_with_fuel(prefix, 2);
    assert(prefix(log, p, 1) == endpoint(p, block, text));
}

proof fn follow(
    doc: Document, block: NodeId, body: String, after: Document, log: Seq<Change>, p: TextBlockPosition,
)
    requires
        target(doc, block), 0 < body@.len(), fits(doc, body@.len()), in_bounds(doc, p),
        outcome(doc, seq![edit(doc, block, body)], Some((after, log))),
        log == insertion(block, body@),
    ensures
        mappable(log, p), admissible(log, p),
        prefix(log, p, log.len() as int) == endpoint(p, block, body@),
        in_bounds(after, endpoint(p, block, body@)),
{
    let xs = seq![edit(doc, block, body)];
    reveal_with_fuel(budget, 2);
    assert(budget(xs, 0) == body@.len());
    assert(batch(doc, xs));
    position(doc, xs, after, log, p);
    if p.block == block { boundary(doc, p); }
    point(log, p, block, body@);
}

// Map the original anchor and focus separately, even when they coincide
// at the boundary with different affinities or cross block boundaries.
pub(crate) fn transport(
    doc: &Document, block: NodeId, Ghost(body): Ghost<String>, after: &Document,
    cs: &ChangeSet, span: BlockSpan,
) -> (out: BlockSpan)
    requires
        target(*doc, block), 0 < body@.len(), fits(*doc, body@.len()),
        outcome(*doc, seq![edit(*doc, block, body)], Some((*after, cs.records()))),
        cs.records() == insertion(block, body@), valid_span(*doc, span),
    ensures
        valid_span(*after, caret(block, body@)),
        valid_span(*after, out), out == mapped(span, block, body@),
        out.anchor.block == span.anchor.block, out.focus.block == span.focus.block,
        out.anchor.affinity == span.anchor.affinity, out.focus.affinity == span.focus.affinity,
{
    proof {
        let start = TextBlockPosition { block, offset: 0, affinity: Affinity::Downstream };
        boundary(*doc, start);
        follow(*doc, block, body, *after, cs.records(), start);
        span_bounds(*after, caret(block, body@));
        span_bounds(*doc, span);
        follow(*doc, block, body, *after, cs.records(), span.anchor);
        follow(*doc, block, body, *after, cs.records(), span.focus);
        assert(cs.can_map_selection(span));
    }
    let result = cs.map_selection(span);
    assert(result.is_ok());
    let out = result.unwrap();
    proof {
        assert(out == mapped(span, block, body@));
        span_bounds(*after, out);
    }
    out
}
}
