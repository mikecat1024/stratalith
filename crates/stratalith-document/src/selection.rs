use crate::{Document, PositionError, TextBlockPosition};

/// Keep the direction of a selection while a user drags or holds Shift.
/// The anchor stays where the gesture started and the focus follows the caret.
/// Use [`Self::caret`] for an insertion point with no selected content.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct BlockSpan {
    anchor: TextBlockPosition,
    focus: TextBlockPosition,
}

impl BlockSpan {
    pub(crate) fn map(
        self,
        mut convert: impl FnMut(TextBlockPosition) -> TextBlockPosition,
    ) -> Self {
        BlockSpan {
            anchor: convert(self.anchor),
            focus: convert(self.focus),
        }
    }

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
    pub fn new(anchor: TextBlockPosition, focus: TextBlockPosition) -> Self {
        Self { anchor, focus }
    }

    pub fn caret(at: TextBlockPosition) -> Self {
        Self::new(at, at)
    }

    pub fn anchor(&self) -> TextBlockPosition {
        self.anchor
    }

    pub fn focus(&self) -> TextBlockPosition {
        self.focus
    }

    /// Checks that both endpoints resolve to text positions in this document.
    ///
    /// ```
    /// use stratalith_document::{builder::*, Affinity, BlockSpan, TextBlockPosition};
    /// let doc = document([paragraph([text("a")])])?;
    /// let at = TextBlockPosition { block: doc.blocks()[0], offset: 2, affinity: Affinity::Upstream };
    ///
    /// let result = BlockSpan::caret(at).validate(&doc);
    ///
    /// assert!(result.is_err());
    /// # Ok::<(), Box<dyn std::error::Error>>(())
    /// ```
    pub fn validate(self, document: &Document) -> Result<(), PositionError> {
        self.anchor.to_node_position(document)?;
        self.focus.to_node_position(document)?;
        Ok(())
    }

    /// Find the first and last positions to copy or replace, regardless of
    /// which way the user dragged. Both endpoints must resolve in this document.
    ///
    /// # Examples
    ///
    /// In a backward selection, the focus is the start of the range.
    ///
    /// ```
    /// use stratalith_document::builder::{document, paragraph, text};
    /// use stratalith_document::{Affinity, TextBlockPosition, BlockSpan};
    ///
    /// let doc = document([paragraph([text("one")]), paragraph([text("two")])]).unwrap();
    /// let (first, second) = (doc.blocks()[0], doc.blocks()[1]);
    /// let anchor = TextBlockPosition { block: second, offset: 2, affinity: Affinity::Downstream };
    /// let focus = TextBlockPosition { block: first, offset: 1, ..anchor };
    /// let selection = BlockSpan::new(anchor, focus);
    ///
    /// let [start, end] = selection.ordered_endpoints(&doc).unwrap();
    ///
    /// assert_eq!((start.block, start.offset), (first, 1));
    /// assert_eq!((end.block, end.offset), (second, 2));
    /// ```
    pub fn ordered_endpoints(
        self,
        document: &Document,
    ) -> Result<[TextBlockPosition; 2], PositionError> {
        self.validate(document)?;
        Ok(self.order_valid_endpoints(document))
    }

    pub(crate) fn order_valid_endpoints(self, document: &Document) -> [TextBlockPosition; 2] {
        let (anchor, focus) = (self.anchor(), self.focus());
        let anchor_first = if anchor.block == focus.block {
            anchor.offset <= focus.offset
        } else {
            let first = document
                .walk()
                .find(|node| node.id() == anchor.block || node.id() == focus.block)
                .expect("validated blocks exist in document order");
            first.id() == anchor.block
        };
        if anchor_first {
            [anchor, focus]
        } else {
            [focus, anchor]
        }
    }
}

#[cfg(test)]
mod tests {
    use super::BlockSpan;
    use crate::builder::{document, emphasis, paragraph, strong, text};
    use crate::kind;
    use crate::{Affinity, Document, NodeId, PositionError, TextBlockPosition};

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
        let anchor = TextBlockPosition {
            block,
            offset: 4,
            affinity: Affinity::Downstream,
        };
        let focus = TextBlockPosition {
            offset: 1,
            ..anchor
        };

        let [start, end] = BlockSpan::new(anchor, focus)
            .ordered_endpoints(&doc)
            .unwrap();

        let start_node = start.to_node_position(&doc).unwrap();
        let end_node = end.to_node_position(&doc).unwrap();

        assert_eq!((start, end), (focus, anchor));
        assert_eq!((start_node.node(), start_node.node_offset()), (left, 1));
        assert_eq!((end_node.node(), end_node.node_offset()), (right, 2));
    }

    #[test]
    fn range_uses_document_order_instead_of_id_allocation_order() {
        let (mut doc, later, _, _) = nested();
        let quote = doc.insert_top_level_block(0, kind::BlockQuote).unwrap();
        let earlier = doc.insert_child(quote, 0, kind::Paragraph.into()).unwrap();
        let anchor = TextBlockPosition {
            block: later,
            offset: 0,
            affinity: Affinity::Downstream,
        };
        let focus = TextBlockPosition {
            block: earlier,
            ..anchor
        };

        let [start, end] = BlockSpan::new(anchor, focus)
            .ordered_endpoints(&doc)
            .unwrap();

        assert_eq!((start.block, end.block), (earlier, later));
    }

    #[test]
    fn equal_block_offsets_keep_anchor_before_focus() {
        let (doc, block, _, _) = nested();
        let anchor = TextBlockPosition {
            block,
            offset: 2,
            affinity: Affinity::Upstream,
        };
        let focus = TextBlockPosition {
            affinity: Affinity::Downstream,
            ..anchor
        };

        let [start, end] = BlockSpan::new(anchor, focus)
            .ordered_endpoints(&doc)
            .unwrap();

        assert_eq!((start, end), (anchor, focus));
    }

    #[test]
    fn range_rejects_an_out_of_bounds_offset_at_either_endpoint() {
        let (doc, block, _, _) = nested();
        let valid = TextBlockPosition {
            block,
            offset: 0,
            affinity: Affinity::Downstream,
        };
        let invalid = TextBlockPosition { offset: 6, ..valid };

        for (anchor, focus) in [(invalid, valid), (valid, invalid)] {
            let result = BlockSpan::new(anchor, focus).ordered_endpoints(&doc);

            assert_eq!(
                result.err(),
                Some(PositionError::OffsetOutOfBounds { offset: 6, len: 5 })
            );
        }
    }
}
