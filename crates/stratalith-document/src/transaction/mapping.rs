use super::dispatch::ChangeSet;
use crate::{BlockSpan, PositionError, TextBlockPosition};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::convert::FromSpec;
#[cfg(verus_keep_ghost)]
use crate::{
    Affinity, Document, Edit, destination::available, dispatch::Transaction,
    removals::{chosen, live_block}, structural_batch::{batch, outcome},
    structural_positions::{mapped, position}, wrapping::in_bounds,
};

#[cfg(verus_keep_ghost)]
verus! {
impl ChangeSet {
    pub open(crate) spec fn can_map_selection(&self, span: BlockSpan) -> bool {
        crate::commit::ready(self.records(), span)
    }

    pub open(crate) spec fn selection_result(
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

    pub(crate) proof fn position_mapping(&self, p: TextBlockPosition)
        ensures
            self.can_map_before(BeforeEditPosition::from_spec(p)) == crate::remap::mappable(self.records(), p),
            forall|r: Result<AfterEditPosition, PositionError>|
                #[trigger] self.position_result(BeforeEditPosition::from_spec(p), r) ==> match r {
                    Ok(q) => crate::remap::outcome(self.records(), p, Ok(TextBlockPosition::from_spec(q))),
                    Err(PositionError::NoCursorPosition(id)) => crate::remap::outcome(self.records(), p, Err(id)),
                    _ => false,
                },
    {}
}
}

/// A position in the document before applying a change set.
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
pub struct BeforeEditPosition(TextBlockPosition);

#[cfg(verus_keep_ghost)]
verus! {
impl BeforeEditPosition {
    pub closed spec fn position(self) -> TextBlockPosition { self.0 }
}

impl vstd::std_specs::convert::FromSpecImpl<TextBlockPosition> for BeforeEditPosition {
    open spec fn obeys_from_spec() -> bool { true }
    closed spec fn from_spec(p: TextBlockPosition) -> Self { Self(p) }
}
}

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
impl From<TextBlockPosition> for BeforeEditPosition {
    /// The position must be valid in the original document of the change set
    /// it will be passed to.
    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r.position() == position))]
    fn from(position: TextBlockPosition) -> Self {
        Self(position)
    }
}

/// A position in the document after applying a change set.
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
pub struct AfterEditPosition(TextBlockPosition);

#[cfg(verus_keep_ghost)]
verus! {
impl AfterEditPosition {
    pub closed spec fn position(self) -> TextBlockPosition { self.0 }
}

impl vstd::std_specs::convert::FromSpecImpl<AfterEditPosition> for TextBlockPosition {
    open spec fn obeys_from_spec() -> bool { true }
    closed spec fn from_spec(p: AfterEditPosition) -> Self { p.0 }
}
}

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
impl From<AfterEditPosition> for TextBlockPosition {
    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == position.position()))]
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
    let anchor = mapped_cursor(changes, selection.anchor);
    let focus = mapped_cursor(changes, selection.focus);
    assert(mapped.is_ok());
    assert(mapped.unwrap().anchor == anchor);
    assert(mapped.unwrap().focus == focus);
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
    changes.get_position_after_edits(BeforeEditPosition::from(p)).unwrap().into()
}
}

#[cfg(verus_keep_ghost)]
verus! {
type Saved = Result<AfterEditPosition, PositionError>;
type Preview = (Document, ChangeSet, Result<BlockSpan, PositionError>, Saved, Saved);

spec fn destination(d: Document, p: TextBlockPosition, r: Saved) -> bool {
    if available(d) {
        let q = r.unwrap().0;
        &&& r.is_ok() && in_bounds(d, q) && q.affinity == p.affinity
        &&& if live_block(d.arena.nodes@, p.block) {
            q.block == p.block
        } else {
            q.offset == 0 && chosen(d.arena.nodes@, d.blocks@,
                Some(TextBlockPosition { block: q.block, offset: 0, affinity: Affinity::Downstream }))
        }
    } else {
        r == Err(PositionError::NoCursorPosition(p.block))
    }
}

// A saved range and two separately saved positions must agree, even
// when the preview removes the last text block. The range maps its
// anchor first, so that block determines the error.
#[verifier::spinoff_prover]
fn preview_structural<H: crate::wrap::EditHandler>(
    doc: &Document, edits: Vec<Edit>, span: BlockSpan,
) -> (r: Result<Preview, H::Error>)
    requires batch(*doc, edits@), in_bounds(*doc, span.anchor), in_bounds(*doc, span.focus),
    ensures match r {
        Err(_) => !crate::identity::permitted(*doc, edits@) || outcome(*doc, edits@, None),
        Ok((d, changes, range, anchor, focus)) => {
            &&& outcome(*doc, edits@, Some((d, changes.records())))
            &&& changes.selection_result(span, range)
            &&& changes.position_result(BeforeEditPosition(span.anchor), anchor)
            &&& changes.position_result(BeforeEditPosition(span.focus), focus)
            &&& destination(d, span.anchor, anchor) && destination(d, span.focus, focus)
            &&& if available(d) {
                &&& range.is_ok() && crate::validation::valid_span(d, range.unwrap())
                &&& range.unwrap().anchor == anchor.unwrap().0
                &&& range.unwrap().focus == focus.unwrap().0
            } else {
                range == Err(PositionError::NoCursorPosition(span.anchor.block))
            }
        },
    },
{
    hide(crate::mixed::exact_result);
    hide(crate::mixed::code_result);
    hide(crate::mixed::code_batch);
    hide(crate::plain::batch);
    hide(crate::plain::result);
    hide(crate::mixed::maps);
    hide(crate::wrap::sound);
    hide(crate::structural_batch::shape);
    hide(crate::structural_width::fits);
    hide(crate::identity::permitted);
    hide(outcome);
    let (staged, changes) = Transaction::<H>::collect(edits).stage(doc)?;
    proof {
        position(*doc, edits@, staged, changes.records(), span.anchor);
        position(*doc, edits@, staged, changes.records(), span.focus);
    }
    let range = changes.map_selection(span);
    let anchor = changes.get_position_after_edits(BeforeEditPosition::from(span.anchor));
    let focus = changes.get_position_after_edits(BeforeEditPosition::from(span.focus));
    proof {
        assert(mapped(staged, changes.records(), span.anchor));
        assert(mapped(staged, changes.records(), span.focus));
        assert(destination(staged, span.anchor, anchor));
        assert(destination(staged, span.focus, focus));
        if available(staged) {
            assert(range.is_ok());
            crate::validation::span_bounds(staged, range.unwrap());
        }
    }
    if range.is_ok() {
        let a: TextBlockPosition = anchor.unwrap().into();
        let f: TextBlockPosition = focus.unwrap().into();
        assert(range.unwrap().anchor == a && range.unwrap().focus == f);
        Ok((staged, changes, range, Ok(AfterEditPosition(a)), Ok(AfterEditPosition(f))))
    } else {
        Ok((staged, changes, range, anchor, focus))
    }
}
}
