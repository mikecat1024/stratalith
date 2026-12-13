use crate::{
    Affinity, BlockSpan, TextBlockPosition, dispatch::ChangeSet, first_position::inside,
    first_steps::{Answer, change}, remap::{admissible, mappable, prefix, valid},
};
use vstd::prelude::*;

verus! {
// In the empty paragraph both affinities start at zero. Only a downstream
// endpoint follows the whole insertion. Hiding the text collapses either end.
pub(crate) open spec fn endpoint(
    p: TextBlockPosition, text: Seq<char>, prior: bool, show: bool,
) -> TextBlockPosition {
    let offset = if prior == show { p.offset }
        else if show && p.affinity == Affinity::Downstream { text.len() as usize }
        else { 0usize };
    TextBlockPosition { block: p.block, offset, affinity: p.affinity }
}

pub(crate) open spec fn mapped(
    span: BlockSpan, text: Seq<char>, prior: bool, show: bool,
) -> BlockSpan {
    BlockSpan {
        anchor: endpoint(span.anchor, text, prior, show),
        focus: endpoint(span.focus, text, prior, show),
    }
}

pub(crate) proof fn follow(
    cs: &ChangeSet, p: TextBlockPosition, text: Seq<char>, prior: bool, show: bool,
)
    requires
        0 < text.len() <= usize::MAX, inside(p, text, prior),
        change(Ok(Some(*cs)), text, prior, show),
    ensures
        admissible(cs.records(), p), mappable(cs.records(), p),
        prefix(cs.records(), p, cs.records().len() as int) == endpoint(p, text, prior, show),
        inside(endpoint(p, text, prior, show), text, show),
{
    let log = cs.records();
    assert(log == cs.0@ && log.len() == 1);
    assert(valid(p, log[0]));
    assert forall|i: int| 0 <= i < log.len() implies #[trigger] valid(prefix(log, p, i), log[i]) by {
        assert(i == 0 && prefix(log, p, i) == p);
    }
    reveal_with_fuel(prefix, 2);
    assert(prefix(log, p, 1) == endpoint(p, text, prior, show));
}

pub(crate) fn transport(
    reply: &Answer, Ghost(text): Ghost<Seq<char>>, Ghost(prior): Ghost<bool>, Ghost(show): Ghost<bool>,
    span: BlockSpan,
) -> (out: BlockSpan)
    requires
        change(*reply, text, prior, show), 0 < text.len() <= usize::MAX,
        inside(span.anchor, text, prior), inside(span.focus, text, prior),
    ensures
        out == mapped(span, text, prior, show),
        inside(out.anchor, text, show), inside(out.focus, text, show),
        out.anchor.affinity == span.anchor.affinity, out.focus.affinity == span.focus.affinity,
{
    let Ok(Some(cs)) = reply else { return span; };
    proof {
        follow(cs, span.anchor, text, prior, show);
        follow(cs, span.focus, text, prior, show);
        assert(cs.can_map_selection(span));
    }
    let result = cs.map_selection(span);
    assert(result.is_ok());
    result.unwrap()
}
}
