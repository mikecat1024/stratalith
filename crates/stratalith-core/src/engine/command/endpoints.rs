use crate::{BlockSpan, Document, PositionError, TextBlockPosition};
#[cfg(not(verus_keep_ghost))]
use super::replacement;
#[cfg(verus_keep_ghost)]
use crate::{
    NodeId, command_replacement as replacement, preorder, span_order,
    validation::{checkable, span_bounds, valid_span}, wrap::sound, wrapping::in_bounds,
};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {
pub(crate) open spec fn ordered(
    doc: Document, selection: BlockSpan, p: [TextBlockPosition; 2],
) -> bool {
    let a = selection.anchor;
    let f = selection.focus;
    &&& in_bounds(doc, p[0]) && in_bounds(doc, p[1])
    &&& if a.block == f.block {
        &&& p[0] == (if a.offset < f.offset { a } else { f })
        &&& p[1] == (if a.offset > f.offset { a } else { f })
    } else {
        span_order::ordered(doc, selection, p) && p[0].block != p[1].block
    }
}
}

// A caret may have two affinities at the same offset. The focus determines
// where typing goes. A nonempty selection is replaced at its ordered start.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires sound(*document), valid_span(*document, selection) || (
        checkable(*document, selection) && (selection.anchor.block != selection.focus.block
            || selection.anchor.offset != selection.focus.offset)
    ),
    ensures r.is_ok() == valid_span(*document, selection),
        r.is_ok() ==> ordered(*document, selection, r.unwrap()),
))]
pub(super) fn selected_endpoints(
    document: &Document,
    selection: BlockSpan,
) -> Result<[TextBlockPosition; 2], PositionError> {
    #[cfg(verus_keep_ghost)]
    proof! {
        crate::selection::positions(selection);
        span_bounds(*document, selection);
    }
    let (anchor, focus) = (selection.anchor(), selection.focus());
    if anchor.block == focus.block {
        replacement::local_endpoints(document, anchor, focus)
    } else {
        let result = selection.ordered_endpoints(document);
        #[cfg(verus_keep_ghost)]
        proof! {
            if let Ok(p) = result {
                preorder::complete(*document);
                let (ids, stacks) = choose|ids: Seq<NodeId>, stacks: Seq<Seq<NodeId>>|
                    #[trigger] preorder::preorder(*document, ids, stacks);
                span_order::order_for(*document, selection, p, ids, stacks);
            }
        }
        result
    }
}
