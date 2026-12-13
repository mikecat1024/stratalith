use crate::{NodeId, TextBlockPosition, remap::{self, Change}};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// Keep the direction of a selection while a user drags or holds Shift.
/// The anchor stays where the gesture started and the focus follows the caret.
/// Use [`Self::caret`] for an insertion point with no selected content.
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
#[cfg_attr(verus_keep_ghost, derive(vstd::prelude::Structural))]
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct BlockSpan {
    pub(crate) anchor: TextBlockPosition,
    pub(crate) focus: TextBlockPosition,
}

#[cfg(verus_keep_ghost)]
verus! {
pub closed spec fn endpoints(span: BlockSpan, anchor: TextBlockPosition, focus: TextBlockPosition) -> bool {
    span.anchor == anchor && span.focus == focus
}

pub(crate) proof fn unpack(span: BlockSpan, anchor: TextBlockPosition, focus: TextBlockPosition)
    requires endpoints(span, anchor, focus),
    ensures span.anchor == anchor, span.focus == focus,
{}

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

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
impl BlockSpan {
    /// Creates a directional selection from its origin to its active end.
    ///
    /// ```
    /// use stratalith_document::{builder, Affinity, TextBlockPosition, BlockSpan};
    /// let doc = builder::document([builder::paragraph([builder::text("AB")])])?;
    /// let end = TextBlockPosition { block: doc.blocks()[0], offset: 2, affinity: Affinity::Upstream };
    /// let start = TextBlockPosition { offset: 0, ..end };
    ///
    /// let backward = BlockSpan::new(end, start);
    ///
    /// assert_eq!(backward.anchor(), end);
    /// assert_eq!(backward.focus(), start);
    /// # Ok::<(), Box<dyn std::error::Error>>(())
    /// ```
    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures endpoints(r, anchor, focus)))]
    pub fn new(anchor: TextBlockPosition, focus: TextBlockPosition) -> Self {
        Self { anchor, focus }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures endpoints(r, at, at)))]
    pub fn caret(at: TextBlockPosition) -> Self {
        Self::new(at, at)
    }
}
