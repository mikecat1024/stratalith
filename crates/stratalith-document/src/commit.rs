use crate::{NodeId, TextBlockPosition, remap::{self, Change}};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// Keep the direction of a selection while a user drags or holds Shift.
/// The anchor stays where the gesture started and the focus follows the caret.
/// Use [`Self::caret`] for an insertion point with no selected content.
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct BlockSpan {
    pub(crate) anchor: TextBlockPosition,
    pub(crate) focus: TextBlockPosition,
}

#[cfg(verus_keep_ghost)]
verus! {
pub(crate) open spec fn ready(cs: Seq<Change>, span: BlockSpan) -> bool {
    &&& remap::mappable(cs, span.anchor)
    &&& remap::admissible(cs, span.anchor) ==> remap::mappable(cs, span.focus)
}

pub(crate) open spec fn mapped(cs: Seq<Change>, span: BlockSpan, r: Result<BlockSpan, NodeId>) -> bool {
    match r {
        Ok(after) => remap::outcome(cs, span.anchor, Ok(after.anchor))
            && remap::outcome(cs, span.focus, Ok(after.focus)),
        Err(id) => remap::outcome(cs, span.anchor, Err(id))
            || (remap::admissible(cs, span.anchor) && remap::outcome(cs, span.focus, Err(id))),
    }
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires ready(changes@, selection),
    ensures mapped(changes@, selection, r),
))]
pub(crate) fn map_selection(
    changes: &[Change],
    selection: BlockSpan,
) -> Result<BlockSpan, NodeId> {
    Ok(BlockSpan {
        anchor: remap::apply(changes, selection.anchor)?,
        focus: remap::apply(changes, selection.focus)?,
    })
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires match selection {
        Some(span) => ready(changes@, *span),
        None => true,
    },
    ensures
        r.is_ok() ==> *final(document) == staged,
        r.is_err() ==> *final(document) == *old(document),
        match selection {
            None => r.is_ok(),
            Some(span) => match r {
                Ok(()) => mapped(changes@, *span, Ok(*final(span))),
                Err(id) => *final(span) == *span && mapped(changes@, *span, Err(id)),
            },
        },
))]
pub(crate) fn commit<D>(
    document: &mut D,
    selection: Option<&mut BlockSpan>,
    staged: D,
    changes: &[Change],
) -> Result<(), NodeId> {
    if let Some(span) = selection {
        *span = map_selection(changes, *span)?;
    }
    *document = staged;
    Ok(())
}
