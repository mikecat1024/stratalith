use crate::{Document, NodeId, TextBlock};

/// Chooses which side of an inline boundary a position belongs to.
///
/// # Examples
///
/// At the boundary in `Hello **world**`, offset 6 can resolve to the end of
/// `"Hello "` or the start of the bold `"world"`.
///
/// ```
/// use stratalith_document::builder::{document, paragraph, strong, text};
/// use stratalith_document::{Affinity, TextBlockPosition};
///
/// let (mut plain, mut world) = (None, None);
/// let doc = document([paragraph([
///     text("Hello ").capture(&mut plain),
///     strong([text("world").capture(&mut world)]),
/// ])]).unwrap();
///
/// let boundary = TextBlockPosition { block: doc.blocks()[0], offset: 6, affinity: Affinity::Upstream };
/// let upstream = boundary.to_node_position(&doc).unwrap();
/// let downstream = TextBlockPosition {
///     affinity: Affinity::Downstream,
///     ..boundary
/// }.to_node_position(&doc).unwrap();
///
/// assert_eq!((upstream.node(), upstream.node_offset()), (plain.unwrap(), 6));
/// assert_eq!((downstream.node(), downstream.node_offset()), (world.unwrap(), 0));
/// ```
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Affinity {
    Upstream,
    Downstream,
}

/// Address an edit by its offset from the start of a text-bearing block.
/// For example, a selection can cross a bold span while both endpoints are
/// measured from the start of the same paragraph.
///
/// Cursor-position-based lengths count one unit per Unicode scalar value in text.
/// Breaks and images occupy one unit each. Image descriptions do not add units.
/// Inline HTML is an opaque one-unit object. Combining sequences and emoji
/// sequences may occupy multiple units. The host handles grapheme navigation.
///
/// # Examples
///
/// The position after `😀` in `A😀B` is two Unicode scalar values from the
/// start of the block. The corresponding node offset is also two.
///
/// ```
/// use stratalith_document::builder::{document, paragraph, text};
/// use stratalith_document::{Affinity, TextBlockPosition};
///
/// let mut content = None;
/// let doc = document([paragraph([text("A😀B").capture(&mut content)])]).unwrap();
///
/// let position = TextBlockPosition { block: doc.blocks()[0], offset: 2, affinity: Affinity::Downstream };
/// let node_position = position.to_node_position(&doc).unwrap();
///
/// assert_eq!(node_position.node(), content.unwrap());
/// assert_eq!(node_position.node_offset(), 2);
/// ```
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct TextBlockPosition {
    pub block: NodeId,
    pub offset: usize,
    pub affinity: Affinity,
}

/// Locate a caret within a particular text run or atomic inline, for example
/// when translating a paragraph offset into a cursor in a rendered text run.
pub struct NodePosition {
    node: NodeId,
    node_offset: usize,
}

impl NodePosition {
    pub fn node(&self) -> NodeId {
        self.node
    }

    /// The offset from the start of the node, in the same units as [`TextBlockPosition`].
    pub fn node_offset(&self) -> usize {
        self.node_offset
    }
}

impl TextBlockPosition {
    /// Resolves this position to a node and node-relative offset in `document`.
    ///
    /// # Examples
    ///
    /// A hard break contributes one unit, as does each Unicode scalar value
    /// in a text node.
    ///
    /// ```
    /// use stratalith_document::kind;
    /// use stratalith_document::builder::{document, inline, paragraph, text};
    /// use stratalith_document::{Affinity, TextBlockPosition};
    ///
    /// let mut hard_break = None;
    /// let doc = document([paragraph([
    ///     text("€😀"),
    ///     inline(kind::HardBreak, []).capture(&mut hard_break),
    /// ])]).unwrap();
    ///
    /// let end = TextBlockPosition {
    ///     block: doc.blocks()[0],
    ///     offset: 3,
    ///     affinity: Affinity::Upstream,
    /// }.to_node_position(&doc).unwrap();
    ///
    /// assert_eq!((end.node(), end.node_offset()), (hard_break.unwrap(), 1));
    /// ```
    pub fn to_node_position(self, document: &Document) -> Result<NodePosition, PositionError> {
        let Self {
            block,
            offset,
            affinity,
        } = self;
        let text_block = TextBlock::new(document, block)?;
        let mut start = 0;
        let mut last = NodePosition {
            node: block,
            node_offset: 0,
        };
        for node in text_block.cursor_walk() {
            let len = usize::from(node.cursor_len());
            let end = start + len;
            if offset < end || (offset == end && matches!(affinity, Affinity::Upstream)) {
                return Ok(NodePosition {
                    node: node.id(),
                    node_offset: offset - start,
                });
            }
            last = NodePosition {
                node: node.id(),
                node_offset: len,
            };
            start = end;
        }

        if offset == start {
            Ok(last)
        } else {
            Err(PositionError::OffsetOutOfBounds { offset, len: start })
        }
    }
}

#[derive(Debug)]
#[cfg_attr(test, derive(PartialEq))]
pub enum PositionError {
    ForeignEndpoint,
    InvalidBlockSelection,
    ExpectedTextSelection,
    NodeNotFound(NodeId),
    NotTextBlock(NodeId),
    NoCursorPosition(NodeId),
    OffsetOutOfBounds { offset: usize, len: usize },
}

impl std::fmt::Display for PositionError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::InvalidBlockSelection => f.write_str("selection requires live top-level blocks"),
            Self::ExpectedTextSelection => f.write_str("expected a text selection"),
            Self::ForeignEndpoint => f.write_str("endpoint belongs to another editor"),
            Self::NodeNotFound(id) => write!(f, "node {id:?} was not found"),
            Self::NotTextBlock(id) => write!(f, "node {id:?} is not a text-bearing block"),
            Self::NoCursorPosition(id) => write!(f, "node {id:?} has no cursor position"),
            Self::OffsetOutOfBounds { offset, len } => {
                write!(f, "offset {offset} exceeds block length {len}")
            }
        }
    }
}

impl std::error::Error for PositionError {}

#[cfg(test)]
mod tests {
    use super::{Affinity, PositionError, TextBlockPosition};
    use crate::builder::{block, document, emphasis, inline, paragraph, strong, text};
    use crate::kind;
    use crate::{Document, NodeId};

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
    fn unicode_positions_count_scalar_values_within_each_node() {
        let (doc, block, left, right) = nested();
        let cases = [
            (0, left, 0),
            (1, left, 1),
            (2, right, 0),
            (3, right, 1),
            (4, right, 2),
            (5, right, 3),
        ];

        let results: Vec<_> = cases
            .iter()
            .map(|(offset, _, _)| {
                TextBlockPosition {
                    block,
                    offset: *offset,
                    affinity: Affinity::Downstream,
                }
                .to_node_position(&doc)
                .unwrap()
            })
            .collect();

        for (result, (_, node, node_offset)) in results.iter().zip(cases) {
            assert_eq!((result.node(), result.node_offset()), (node, node_offset));
        }
    }

    #[test]
    fn affinity_selects_opposite_sides_of_nested_boundary() {
        let (doc, block, left, right) = nested();
        let boundary = TextBlockPosition {
            block,
            offset: 2,
            affinity: Affinity::Upstream,
        };

        let upstream = boundary.to_node_position(&doc).unwrap();
        let downstream = TextBlockPosition {
            affinity: Affinity::Downstream,
            ..boundary
        }
        .to_node_position(&doc)
        .unwrap();

        assert_eq!((upstream.node(), upstream.node_offset()), (left, 2));
        assert_eq!((downstream.node(), downstream.node_offset()), (right, 0));
    }

    #[test]
    fn empty_block_resolves_to_itself() {
        let doc = document([paragraph([strong([])])]).unwrap();
        let block = doc.blocks()[0];

        let result = TextBlockPosition {
            block,
            offset: 0,
            affinity: Affinity::Downstream,
        }
        .to_node_position(&doc)
        .unwrap();

        assert_eq!(result.node(), block);
        assert_eq!(result.node_offset(), 0);
    }

    #[test]
    fn images_and_breaks_are_single_units_without_counting_image_description() {
        let mut image = None;
        let doc = document([paragraph([
            inline(
                kind::Image {
                    url: "image.png".into(),
                    title: None,
                },
                [text("long description")],
            )
            .capture(&mut image),
            inline(kind::HardBreak, []),
            inline(kind::InlineHtml("<span>opaque</span>".into()), []),
        ])])
        .unwrap();
        let block = doc.blocks()[0];

        let after_image = TextBlockPosition {
            block,
            offset: 1,
            affinity: Affinity::Upstream,
        };

        let result = after_image.to_node_position(&doc).unwrap();
        let past_end = TextBlockPosition {
            offset: 4,
            ..after_image
        }
        .to_node_position(&doc);

        assert_eq!(
            past_end.err(),
            Some(PositionError::OffsetOutOfBounds { offset: 4, len: 3 })
        );
        assert_eq!(result.node(), image.unwrap());
        assert_eq!(result.node_offset(), 1);
    }

    #[test]
    fn code_blocks_use_scalar_offsets() {
        let doc = document([block(
            kind::CodeBlock {
                language: None,
                code: "€😀".into(),
            },
            [],
        )])
        .unwrap();
        let block = doc.blocks()[0];

        let result = TextBlockPosition {
            block,
            offset: 2,
            affinity: Affinity::Downstream,
        }
        .to_node_position(&doc)
        .unwrap();

        assert_eq!(result.node_offset(), 2);
        assert_eq!(result.node(), block);
    }

    #[test]
    fn out_of_bounds_offsets_are_rejected() {
        let (doc, block, _, _) = nested();

        let result = TextBlockPosition {
            block,
            offset: 6,
            affinity: Affinity::Downstream,
        }
        .to_node_position(&doc);

        assert_eq!(
            result.err(),
            Some(PositionError::OffsetOutOfBounds { offset: 6, len: 5 })
        );
    }

    #[test]
    fn container_blocks_are_not_positions() {
        let doc = document([block(kind::BlockQuote, [])]).unwrap();
        let block = doc.blocks()[0];

        let result = TextBlockPosition {
            block,
            offset: 0,
            affinity: Affinity::Downstream,
        }
        .to_node_position(&doc);

        assert_eq!(result.err(), Some(PositionError::NotTextBlock(block)));
    }

    #[test]
    fn deleted_block_ids_remain_invalid_after_reuse() {
        let (mut doc, block, _, _) = nested();
        doc.remove_node(block).unwrap();
        doc.insert_top_level_block(0, kind::Paragraph).unwrap();

        let result = TextBlockPosition {
            block,
            offset: 0,
            affinity: Affinity::Downstream,
        }
        .to_node_position(&doc);

        assert_eq!(result.err(), Some(PositionError::NodeNotFound(block)));
    }

    #[test]
    fn downstream_skips_empty_text_at_a_boundary() {
        let mut next = None;
        let doc = document([paragraph([
            text("a"),
            text(""),
            text("€").capture(&mut next),
        ])])
        .unwrap();
        let block = doc.blocks()[0];

        let result = TextBlockPosition {
            block,
            offset: 1,
            affinity: Affinity::Downstream,
        }
        .to_node_position(&doc)
        .unwrap();

        assert_eq!(result.node(), next.unwrap());
        assert_eq!(result.node_offset(), 0);
    }

    #[test]
    fn empty_text_resolves_to_its_start() {
        let mut empty = None;
        let doc = document([paragraph([text("").capture(&mut empty)])]).unwrap();
        let block = doc.blocks()[0];

        let result = TextBlockPosition {
            block,
            offset: 0,
            affinity: Affinity::Downstream,
        }
        .to_node_position(&doc)
        .unwrap();

        assert_eq!(result.node(), empty.unwrap());
        assert_eq!(result.node_offset(), 0);
    }
}
