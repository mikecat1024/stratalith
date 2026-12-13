use crate::{
    Affinity, BlockSpan, Document, NodeId, TextBlockPosition, caret, command_replacement,
    dispatch::ChangeSet, first_map::follow, first_steps::change, first_tracked::within,
};
use vstd::prelude::*;

verus! {
pub(crate) open spec fn end(text: Seq<char>) -> BlockSpan {
    let p = TextBlockPosition {
        block: NodeId(0), offset: text.len() as usize, affinity: Affinity::Upstream,
    };
    BlockSpan { anchor: p, focus: p }
}

// A nonempty insertion follows the new text even when the focus was upstream.
pub(crate) fn after(
    doc: &Document, start: TextBlockPosition, stop: TextBlockPosition,
    changes: &ChangeSet, Ghost(text): Ghost<Seq<char>>,
) -> (out: (BlockSpan, (TextBlockPosition, TextBlockPosition)))
    requires
        doc.can_lookup(), start == stop,
        start.block == NodeId(0), start.offset == 0, change(Ok(Some(*changes)), text, false, true),
        0 < text.len() <= usize::MAX,
    ensures out.0 == end(text), within(out.0, text, true), out.1 == (stop, out.0.focus),
{
    let (cursor, affinity) = command_replacement::cursor(start, true);
    proof { follow(changes, cursor, text, false, true); }
    let after = caret::from_changes(changes, cursor, affinity).unwrap();
    let suffix = command_replacement::suffix(doc, cursor, stop, after.focus);
    (after, suffix)
}
}
