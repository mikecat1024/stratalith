use super::dispatch::ChangeSet;
use crate::{BlockSpan, PositionError, TextBlockPosition};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {
impl ChangeSet {
    pub closed spec fn can_map_selection(&self, span: BlockSpan) -> bool {
        crate::commit::ready(self.records(), span)
    }

    pub closed spec fn selection_result(
        &self, span: BlockSpan, result: Result<BlockSpan, PositionError>,
    ) -> bool {
        match result {
            Ok(mapped) => crate::commit::mapped(self.records(), span, Ok(mapped)),
            Err(PositionError::NoCursorPosition(id)) => crate::commit::mapped(self.records(), span, Err(id)),
            _ => false,
        }
    }

    pub closed spec fn can_map_before(&self, before: BeforeEditPosition) -> bool {
        crate::remap::mappable(self.records(), before.0)
    }

    pub closed spec fn position_result(
        &self, before: BeforeEditPosition, result: Result<AfterEditPosition, PositionError>,
    ) -> bool {
        match result {
            Ok(after) => crate::remap::outcome(self.records(), before.0, Ok(after.0)),
            Err(PositionError::NoCursorPosition(id)) => crate::remap::outcome(self.records(), before.0, Err(id)),
            _ => false,
        }
    }
}
}

/// A position in the document before applying a change set.
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
pub struct BeforeEditPosition(TextBlockPosition);

impl From<TextBlockPosition> for BeforeEditPosition {
    /// The position must be valid in the original document of the change set
    /// it will be passed to.
    fn from(position: TextBlockPosition) -> Self {
        Self(position)
    }
}

/// A position in the document after applying a change set.
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
pub struct AfterEditPosition(TextBlockPosition);

impl From<AfterEditPosition> for TextBlockPosition {
    fn from(position: AfterEditPosition) -> Self {
        position.0
    }
}

impl ChangeSet {
    /// Map both endpoints through the changes in order. Removing the last
    /// available text block leaves no destination for a saved position.
    ///
    /// ```
    /// use stratalith_document::{builder, Affinity, TextBlockPosition, Edit, BlockSpan, Transaction};
    /// let doc = builder::document([builder::paragraph([])])?;
    /// let at = TextBlockPosition { block: doc.blocks()[0], offset: 0, affinity: Affinity::Downstream };
    /// let (_, changes) = Transaction::new([Edit::InsertText { at, text: "abc".into() }]).stage(&doc)?;
    ///
    /// let mapped = changes.map_selection(BlockSpan::caret(at))?;
    ///
    /// assert_eq!(mapped.focus().offset, 3);
    /// # Ok::<(), Box<dyn std::error::Error>>(())
    /// ```
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.can_map_selection(selection),
        ensures self.selection_result(selection, r),
    ))]
    pub fn map_selection(&self, selection: BlockSpan) -> Result<BlockSpan, PositionError> {
        match crate::commit::map_selection(self.changes(), selection) {
            Ok(span) => Ok(span),
            Err(id) => Err(PositionError::NoCursorPosition(id)),
        }
    }

    /// Applies the changes in order to a position from the original document.
    /// At an insertion or split, downstream positions follow the new content.
    ///
    /// ```compile_fail,E0308
    /// use stratalith_document::{AfterEditPosition, ChangeSet};
    ///
    /// fn remap(changes: &ChangeSet, after: AfterEditPosition) {
    ///     changes.get_position_after_edits(after);
    /// }
    /// ```
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.can_map_before(before),
        ensures self.position_result(before, r),
    ))]
    pub fn get_position_after_edits(
        &self,
        before: BeforeEditPosition,
    ) -> Result<AfterEditPosition, PositionError> {
        Ok(AfterEditPosition(self.map_position(before.0)?))
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires crate::remap::mappable(self.records(), pos),
        ensures match r {
            Ok(after) => crate::remap::outcome(self.records(), pos, Ok(after)),
            Err(PositionError::NoCursorPosition(id)) => crate::remap::outcome(self.records(), pos, Err(id)),
            _ => false,
        },
    ))]
    pub(super) fn map_position(&self, pos: TextBlockPosition) -> Result<TextBlockPosition, PositionError> {
        match crate::remap::apply(self.changes(), pos) {
            Ok(after) => Ok(after),
            Err(id) => Err(PositionError::NoCursorPosition(id)),
        }
    }
}

#[cfg(verus_keep_ghost)]
verus! {
// Compare both public mapping paths on the same saved endpoints.
fn map_saved(
    changes: &ChangeSet, selection: BlockSpan,
    before: Ghost<crate::Document>, after: Ghost<crate::Document>,
) -> (out: BlockSpan)
    requires crate::mixed::maps(before@, after@, changes.records()),
        crate::wrapping::in_bounds(before@, selection.anchor),
        crate::wrapping::in_bounds(before@, selection.focus),
    ensures crate::wrapping::in_bounds(after@, out.anchor),
        crate::wrapping::in_bounds(after@, out.focus),
        crate::commit::mapped(changes.records(), selection, Ok(out)),
{
    let mapped = changes.map_selection(selection);
    let anchor = changes.get_position_after_edits(BeforeEditPosition(selection.anchor));
    let focus = changes.get_position_after_edits(BeforeEditPosition(selection.focus));
    proof {
        assert(mapped.is_ok());
        assert(anchor.is_ok() && focus.is_ok());
        assert(mapped.unwrap().anchor == anchor.unwrap().0);
        assert(mapped.unwrap().focus == focus.unwrap().0);
    }
    mapped.unwrap()
}
}

#[cfg(verus_keep_ghost)]
verus! {
pub(crate) fn mapped_cursor(changes: &ChangeSet, p: TextBlockPosition) -> (q: TextBlockPosition)
    requires crate::remap::mappable(changes.records(), p),
        crate::remap::admissible(changes.records(), p),
    ensures q == crate::transactions::end(changes.records(), p),
{
    changes.get_position_after_edits(BeforeEditPosition(p)).unwrap().0
}
}
