use crate::{BlockPosition, Document, PositionError};

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Selection {
    pub anchor: BlockPosition,
    pub focus: BlockPosition,
}

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {
spec fn first(d: Document, stack: Seq<crate::NodeId>, a: crate::NodeId, b: crate::NodeId, fuel: int) -> Option<bool>
    decreases fuel
{
    if stack.len() == 0 || fuel <= 0 { None }
    else {
        let id = stack.last();
        match d.arena.lookup(id) {
            None => None,
            Some(n) => if id == a || id == b { Some(id == a) } else {
                first(d, super::resolve::push_order(stack.drop_last(), n.children@, 0), a, b, fuel-1)
            },
        }
    }
}

spec fn order(d: Document, s: Selection) -> Option<bool> {
    if s.anchor.block == s.focus.block { Some(s.anchor.offset <= s.focus.offset) }
    else {
        first(d, super::resolve::push_order(Seq::empty(), d.blocks@, 0),
            s.anchor.block, s.focus.block, d.arena.count() as int)
    }
}

spec fn valid(d: Document, p: BlockPosition) -> bool {
    super::position::valid(d, p)
}

pub closed spec fn ready(d: Document, s: Selection) -> bool {
    &&& super::position::traversable(d, s.anchor.block)
    &&& super::position::traversable(d, s.focus.block)
    &&& valid(d, s.anchor) && valid(d, s.focus) ==> order(d, s).is_some()
}

spec fn ordered(d: Document, s: Selection, r: Range) -> bool {
    if order(d,s) == Some(true) { r.start == s.anchor && r.end == s.focus }
    else { r.start == s.focus && r.end == s.anchor }
}

pub closed spec fn outcome(d: Document, s: Selection, r: Result<Range, PositionError>) -> bool {
    &&& r.is_ok() == (valid(d, s.anchor) && valid(d, s.focus))
    &&& r.is_ok() ==> ordered(d, s, r.unwrap())
}
}

impl Selection {
    pub fn caret(at: BlockPosition) -> Self {
        Self {
            anchor: at,
            focus: at,
        }
    }

    /// Validates both endpoints and returns them in document order.
    ///
    /// # Examples
    ///
    /// In a backward selection, the focus is the start of the range.
    ///
    /// ```
    /// use stratalith_core::builder::{document, paragraph, text};
    /// use stratalith_core::{Affinity, BlockPosition, Selection};
    ///
    /// let doc = document([paragraph([text("one")]), paragraph([text("two")])]).unwrap();
    /// let (first, second) = (doc.blocks()[0], doc.blocks()[1]);
    /// let anchor = BlockPosition { block: second, offset: 2, affinity: Affinity::Downstream };
    /// let focus = BlockPosition { block: first, offset: 1, ..anchor };
    ///
    /// let selection = Selection { anchor, focus };
    /// let range = selection.range(&doc).unwrap();
    ///
    /// assert_eq!((range.start().block, range.start().offset), (first, 1));
    /// assert_eq!((range.end().block, range.end().offset), (second, 2));
    /// ```
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires ready(*document, *self),
        ensures outcome(*document, *self, r),
    ))]
    pub fn range(&self, document: &Document) -> Result<Range, PositionError> {
        self.anchor.to_node_position(document)?;
        self.focus.to_node_position(document)?;
        Ok(self.order_validated(document))
    }

    pub(crate) fn ordered_range(
        self,
        document: &Document,
        validate: impl Fn(BlockPosition) -> Result<(), PositionError>,
    ) -> Result<Range, PositionError> {
        validate(self.anchor)?;
        validate(self.focus)?;
        Ok(self.order_validated(document))
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires order(*document, self).is_some(),
        ensures ordered(*document, self, r),
    ))]
    fn order_validated(self, document: &Document) -> Range {
        let Selection { anchor, focus } = self;
        let anchor_first = if anchor.block == focus.block {
            anchor.offset <= focus.offset
        } else {
            self.anchor_first(document)
        };
        let (start, end) = if anchor_first {
            (anchor, focus)
        } else {
            (focus, anchor)
        };
        Range { start, end }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.anchor.block != self.focus.block, order(*d, self).is_some(),
        ensures Some(r) == order(*d, self),
    ))]
    fn anchor_first(self, d: &Document) -> bool {
        let mut stack = Vec::with_capacity(d.blocks.len());
        super::resolve::push_children(&mut stack, &d.blocks);
        #[cfg(verus_keep_ghost)]
        #[verifier::spec]
        let mut fuel: int;
        #[cfg(verus_keep_ghost)]
        proof! { fuel = d.arena.count() as int; }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                0 <= fuel,
                order(*d, self).is_some(),
                first(*d, stack@, self.anchor.block, self.focus.block, fuel) == order(*d, self),
            decreases fuel,
        ))]
        loop {
            let id = stack
                .pop()
                .expect("validated blocks exist in document order");
            if id == self.anchor.block || id == self.focus.block {
                return id == self.anchor.block;
            }
            let node = d.arena.get(id).expect("linked nodes exist");
            super::resolve::push_children(&mut stack, &node.children);
            #[cfg(verus_keep_ghost)]
            proof! { fuel = fuel - 1; }
        }
    }
}

/// Ordered, validated endpoints. A document mutation requires resolving again.
///
/// Use [`Selection::range`] to obtain a range from a selection.
/// The endpoints are private so callers cannot bypass validation and ordering.
///
/// ```compile_fail
/// use stratalith_core::{BlockPosition, Range};
///
/// fn unchecked_range(start: BlockPosition, end: BlockPosition) -> Range {
///     Range { start, end }
/// }
/// ```
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
pub struct Range {
    start: BlockPosition,
    end: BlockPosition,
}

impl Range {
    pub fn start(&self) -> BlockPosition {
        self.start
    }

    pub fn end(&self) -> BlockPosition {
        self.end
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::builder::{document, emphasis, paragraph, strong, text};
    use crate::{Affinity, BlockKind, NodeId};

    fn nested() -> (Document, NodeId, NodeId, NodeId) {
        let (mut left, mut right) = (None, None);
        let doc = document([paragraph([
            text("€😀").capture(&mut left),
            strong([emphasis([text("e\u{301}s").capture(&mut right)])]),
        ])])
        .unwrap();
        let block = doc.blocks()[0];
        (doc, block, left.unwrap(), right.unwrap())
    }

    #[test]
    fn reversed_selection_crosses_nested_inlines() {
        let (doc, block, left, right) = nested();
        let anchor = BlockPosition {
            block,
            offset: 4,
            affinity: Affinity::Downstream,
        };
        let focus = BlockPosition {
            offset: 1,
            ..anchor
        };

        let range = Selection { anchor, focus }.range(&doc).unwrap();

        let start = range.start().to_node_position(&doc).unwrap();
        let end = range.end().to_node_position(&doc).unwrap();

        assert_eq!((range.start(), range.end()), (focus, anchor));
        assert_eq!((start.node(), start.node_offset()), (left, 1));
        assert_eq!((end.node(), end.node_offset()), (right, 2));
    }

    #[test]
    fn range_uses_document_order_instead_of_id_allocation_order() {
        let (mut doc, later, _, _) = nested();
        let quote = doc.insert_block(0, BlockKind::BlockQuote).unwrap();
        let earlier = doc
            .insert_child_block(quote, 0, BlockKind::Paragraph)
            .unwrap();
        let anchor = BlockPosition {
            block: later,
            offset: 0,
            affinity: Affinity::Downstream,
        };
        let focus = BlockPosition {
            block: earlier,
            ..anchor
        };

        let range = Selection { anchor, focus }.range(&doc).unwrap();

        assert_eq!((range.start().block, range.end().block), (earlier, later));
    }

    #[test]
    fn equal_block_offsets_keep_anchor_before_focus() {
        let (doc, block, _, _) = nested();
        let anchor = BlockPosition {
            block,
            offset: 2,
            affinity: Affinity::Upstream,
        };
        let focus = BlockPosition {
            affinity: Affinity::Downstream,
            ..anchor
        };

        let range = Selection { anchor, focus }.range(&doc).unwrap();

        assert_eq!((range.start(), range.end()), (anchor, focus));
    }

    #[test]
    fn range_rejects_an_out_of_bounds_offset_at_either_endpoint() {
        let (doc, block, _, _) = nested();
        let valid = BlockPosition {
            block,
            offset: 0,
            affinity: Affinity::Downstream,
        };
        let invalid = BlockPosition { offset: 6, ..valid };

        for (anchor, focus) in [(invalid, valid), (valid, invalid)] {
            let result = Selection { anchor, focus }.range(&doc);

            assert_eq!(
                result.err(),
                Some(PositionError::OffsetOutOfBounds { offset: 6, len: 5 })
            );
        }
    }
}
