use crate::{Affinity, BlockPosition};
use crate::{BlockKind, Document, NodeId, NodeKind};

/// A position resolved to a node within its block.
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
pub struct NodePosition {
    node: NodeId,
    node_offset: usize,
}

impl NodePosition {
    pub fn node(&self) -> NodeId {
        self.node
    }

    /// The offset from the start of the node, in the same units as [`BlockPosition`].
    pub fn node_offset(&self) -> usize {
        self.node_offset
    }
}

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {
pub closed spec fn traversable(doc: Document, id: NodeId) -> bool {
    let a = doc.arena;
    match a.lookup(id) {
        Some(node) if matches!(node.kind, NodeKind::Block(BlockKind::Paragraph | BlockKind::Heading { .. })) => {
            let stack = super::resolve::push_order(Seq::empty(), node.children@, 0);
            let width = super::resolve::span(a, stack, a.count() as int);
            width.is_some() && width.unwrap() <= usize::MAX
        },
        _ => true,
    }
}

pub closed spec fn valid(d: Document, p: BlockPosition) -> bool {
    match d.arena.lookup(p.block) {
        None => false,
        Some(node) => match node.kind {
            NodeKind::Block(BlockKind::Paragraph | BlockKind::Heading { .. }) => {
                let stack = super::resolve::push_order(Seq::empty(), node.children@, 0);
                p.offset <= super::resolve::span(d.arena, stack, d.arena.count() as int).unwrap()
            },
            NodeKind::Block(BlockKind::CodeBlock { code, .. }) => p.offset <= code@.len(),
            _ => false,
        },
    }
}

pub closed spec fn outcome(doc: Document, pos: BlockPosition, r: Result<NodePosition, PositionError>) -> bool {
    let a = doc.arena;
    let id = pos.block;
    let p = pos.offset;
    match a.lookup(id) {
        None => r == Err(PositionError::NodeNotFound(id)),
        Some(node) => match node.kind {
            NodeKind::Block(BlockKind::Paragraph | BlockKind::Heading { .. }) => {
                let stack = super::resolve::push_order(Seq::empty(), node.children@, 0);
                let len = super::resolve::span(a, stack, a.count() as int).unwrap();
                let result = super::resolve::walk(a, stack, a.count() as int, p as int,
                    pos.affinity == Affinity::Upstream, 0, (id, 0));
                if p <= len {
                    r.is_ok() && result == Some(Ok((r.unwrap().node, r.unwrap().node_offset)))
                } else {
                    r == Err(PositionError::OffsetOutOfBounds { offset: p, len: len as usize })
                }
            },
            NodeKind::Block(BlockKind::CodeBlock { code, .. }) => {
                if p <= code@.len() {
                    r == Ok(NodePosition { node: id, node_offset: p })
                } else {
                    r == Err(PositionError::OffsetOutOfBounds { offset: p, len: code@.len() as usize })
                }
            },
            _ => r == Err(PositionError::NotTextBlock(id)),
        },
    }
}
}

impl BlockPosition {
    /// Resolves this position to a node and node-relative offset in `document`.
    ///
    /// # Examples
    ///
    /// A hard break contributes one unit, as does each Unicode scalar value
    /// in a text node.
    ///
    /// ```
    /// use stratalith_core::builder::{document, inline, paragraph, text};
    /// use stratalith_core::{Affinity, BlockPosition, InlineKind};
    ///
    /// let mut hard_break = None;
    /// let doc = document([paragraph([
    ///     text("€😀"),
    ///     inline(InlineKind::HardBreak, []).capture(&mut hard_break),
    /// ])]).unwrap();
    ///
    /// let end = BlockPosition {
    ///     block: doc.blocks()[0],
    ///     offset: 3,
    ///     affinity: Affinity::Upstream,
    /// }.to_node_position(&doc).unwrap();
    ///
    /// assert_eq!((end.node(), end.node_offset()), (hard_break.unwrap(), 1));
    /// ```
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires traversable(*document, self.block),
        ensures outcome(*document, self, r), r.is_ok() == valid(*document, self),
    ))]
    pub fn to_node_position(self, document: &Document) -> Result<NodePosition, PositionError> {
        let block = document
            .arena
            .get(self.block)
            .ok_or(PositionError::NodeNotFound(self.block))?;
        match &block.kind {
            NodeKind::Block(BlockKind::Paragraph | BlockKind::Heading { .. }) => {
                match super::resolve::resolve(
                    &document.arena,
                    self.block,
                    &block.children,
                    self.offset,
                    matches!(self.affinity, Affinity::Upstream),
                ) {
                    Ok((node, node_offset)) => Ok(NodePosition { node, node_offset }),
                    Err(len) => Err(PositionError::OffsetOutOfBounds {
                        offset: self.offset,
                        len,
                    }),
                }
            }
            NodeKind::Block(BlockKind::CodeBlock { code, .. }) => {
                let len = code.chars().count();
                if self.offset > len {
                    return Err(PositionError::OffsetOutOfBounds {
                        offset: self.offset,
                        len,
                    });
                }
                Ok(NodePosition {
                    node: self.block,
                    node_offset: self.offset,
                })
            }
            _ => Err(PositionError::NotTextBlock(self.block)),
        }
    }
}

#[derive(Debug)]
#[cfg_attr(test, derive(PartialEq))]
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
pub enum PositionError {
    NodeNotFound(NodeId),
    NotTextBlock(NodeId),
    OffsetOutOfBounds { offset: usize, len: usize },
}

impl std::fmt::Display for PositionError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::NodeNotFound(id) => write!(f, "node {id:?} was not found"),
            Self::NotTextBlock(id) => write!(f, "node {id:?} is not a text-bearing block"),
            Self::OffsetOutOfBounds { offset, len } => {
                write!(f, "offset {offset} exceeds block length {len}")
            }
        }
    }
}

impl std::error::Error for PositionError {}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::InlineKind;
    use crate::builder::{block, document, emphasis, inline, paragraph, strong, text};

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
                BlockPosition {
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
        let boundary = BlockPosition {
            block,
            offset: 2,
            affinity: Affinity::Upstream,
        };

        let upstream = boundary.to_node_position(&doc).unwrap();
        let downstream = BlockPosition {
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

        let result = BlockPosition {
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
                InlineKind::Image {
                    url: "image.png".into(),
                    title: None,
                },
                [text("long description")],
            )
            .capture(&mut image),
            inline(InlineKind::HardBreak, []),
            inline(InlineKind::Html("<span>opaque</span>".into()), []),
        ])])
        .unwrap();
        let block = doc.blocks()[0];

        let after_image = BlockPosition {
            block,
            offset: 1,
            affinity: Affinity::Upstream,
        };

        let result = after_image.to_node_position(&doc).unwrap();
        let past_end = BlockPosition {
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
            BlockKind::CodeBlock {
                language: None,
                code: "€😀".into(),
            },
            [],
        )])
        .unwrap();
        let block = doc.blocks()[0];

        let result = BlockPosition {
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

        let result = BlockPosition {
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
        let doc = document([block(BlockKind::BlockQuote, [])]).unwrap();
        let block = doc.blocks()[0];

        let result = BlockPosition {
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
        doc.insert_block(0, BlockKind::Paragraph).unwrap();

        let result = BlockPosition {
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

        let result = BlockPosition {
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

        let result = BlockPosition {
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
