use super::{Document, NodeId, cursor, tree::Node};
use crate::PositionError;
#[cfg(verus_keep_ghost)]
use crate::{ancestor::is_block, wrap::sound};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// A paragraph, heading, or code block borrowed from its document.
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
pub struct TextBlock<'doc> {
    pub(super) document: &'doc Document,
    pub(super) node: &'doc Node,
}

#[cfg(verus_keep_ghost)]
verus! {
impl<'doc> TextBlock<'doc> {
    pub open(crate) spec fn lookup(
        document: &'doc Document, id: NodeId, r: Result<Self, PositionError>,
    ) -> bool {
        let m = document.arena.nodes@;
        if !m.contains_key(id.0) {
            r == Err(PositionError::NodeNotFound(id))
        } else if !is_block(m[id.0].kind) {
            r == Err(PositionError::NotTextBlock(id))
        } else {
            r matches Ok(block) && block.document == document && *block.node == m[id.0]
                && block.node.id == id
        }
    }

    pub open(crate) spec fn borrowed(&self) -> Node { *self.node }

    pub open(crate) spec fn width(&self) -> nat {
        cursor::subtree_width(self.document.arena.nodes@, self.node.id)
    }

    pub open(crate) spec fn measurable(&self) -> bool {
        &&& sound(*self.document)
        &&& self.document.arena.nodes@.contains_key(self.node.id.0)
        &&& self.width() <= usize::MAX
    }
}
}

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
impl<'doc> TextBlock<'doc> {
    /// Returns [`PositionError::NodeNotFound`] for a missing node, or
    /// [`PositionError::NotTextBlock`] for a node other than a paragraph, heading, or code block.
    ///
    /// ```
    /// use stratalith_document::{PositionError, builder::{document, paragraph, text}};
    /// let mut leaf = None;
    /// let doc = document([paragraph([text("abc").capture(&mut leaf)])])?;
    /// let id = leaf.unwrap();
    ///
    /// let result = stratalith_document::TextBlock::new(&doc, id);
    ///
    /// assert!(matches!(result, Err(PositionError::NotTextBlock(node)) if node == id));
    /// # Ok::<(), Box<dyn std::error::Error>>(())
    /// ```
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires document.can_lookup(),
        ensures Self::lookup(document, id, r),
    ))]
    pub fn new(document: &'doc Document, id: NodeId) -> Result<Self, PositionError> {
        let node = super::resolve::text_block(document, id)?;
        Ok(Self { document, node })
    }

    /// ```
    /// use stratalith_document::{builder::{document, paragraph}, kind};
    /// let doc = document([paragraph([])])?;
    /// let block = stratalith_document::TextBlock::new(&doc, doc.blocks()[0])?;
    ///
    /// let node = block.node();
    ///
    /// assert!(node.is_kind(kind::Paragraph));
    /// # Ok::<(), Box<dyn std::error::Error>>(())
    /// ```
    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures *r == self.borrowed()))]
    pub fn node(&self) -> &'doc Node {
        self.node
    }

    /// Find the offset for a caret at the end of a live paragraph, heading,
    /// or code block. Use this length for an End-key command even when the
    /// block contains multibyte text or images.
    ///
    /// ```
    /// use stratalith_document::{builder};
    /// let doc = builder::document([builder::paragraph([builder::text("abc")])])?;
    /// let block = stratalith_document::TextBlock::new(&doc, doc.blocks()[0])?;
    ///
    /// let length = block.cursor_len();
    ///
    /// assert_eq!(length, 3);
    /// # Ok::<(), Box<dyn std::error::Error>>(())
    /// ```
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.measurable(),
        ensures r == self.width(),
    ))]
    pub fn cursor_len(&self) -> usize {
        cursor::length(&self.document.arena, self.node.id())
    }
}
