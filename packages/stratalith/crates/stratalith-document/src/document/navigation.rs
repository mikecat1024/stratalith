use super::{Document, DocumentError, Node, NodeId, WalkStep};
use crate::kind;
use crate::{Affinity, CursorKind, CursorLen, NodeKind, PositionError, TextBlockPosition};

/// A node visited by [`TextBlock::cursor_walk`].
pub struct CursorNode<'doc> {
    id: NodeId,
    kind: CursorKind<'doc>,
}

enum Walk<'doc> {
    EnterContainer(NodeId),
    Node(CursorNode<'doc>),
}

impl<'doc> Walk<'doc> {
    fn step(node: &'doc Node) -> WalkStep<Self> {
        let id = node.id();
        match CursorNode::from_node(node) {
            Some(cursor) => WalkStep::SkipChildren(Self::Node(cursor)),
            None => WalkStep::Descend(Self::EnterContainer(id)),
        }
    }

    fn id(&self) -> NodeId {
        match self {
            Self::EnterContainer(id) => *id,
            Self::Node(node) => node.id(),
        }
    }
}

impl<'doc> CursorNode<'doc> {
    /// Checks only the node kind, so text inside an image description also qualifies.
    /// The cursor walk skips the description because the image occupies one cursor unit.
    pub(super) fn from_node(node: &'doc Node) -> Option<Self> {
        Some(Self {
            id: node.id(),
            kind: CursorKind::try_from(node.kind()).ok()?,
        })
    }

    /// ```
    /// use stratalith_document::builder;
    /// let doc = builder::document([builder::paragraph([builder::text("猫😀")])])?;
    /// let block = stratalith_document::TextBlock::new(&doc, doc.blocks()[0])?;
    /// let node = block.cursor_walk().next().unwrap();
    ///
    /// let id = node.id();
    ///
    /// assert_eq!(id, block.node().children()[0]);
    /// # Ok::<(), Box<dyn std::error::Error>>(())
    /// ```
    pub fn id(&self) -> NodeId {
        self.id
    }

    /// ```
    /// use stratalith_document::{builder, CursorKind};
    /// let doc = builder::document([builder::paragraph([builder::text("猫😀")])])?;
    /// let block = stratalith_document::TextBlock::new(&doc, doc.blocks()[0])?;
    /// let node = block.cursor_walk().next().unwrap();
    ///
    /// let kind = node.kind();
    ///
    /// assert!(matches!(kind, CursorKind::Text(text) if text.0 == "猫😀"));
    /// # Ok::<(), Box<dyn std::error::Error>>(())
    /// ```
    pub fn kind(&self) -> &CursorKind<'doc> {
        &self.kind
    }

    /// ```
    /// use stratalith_document::builder;
    /// let doc = builder::document([builder::paragraph([builder::text("猫😀")])])?;
    /// let block = stratalith_document::TextBlock::new(&doc, doc.blocks()[0])?;
    /// let node = block.cursor_walk().next().unwrap();
    ///
    /// let length = node.cursor_len();
    ///
    /// assert_eq!(usize::from(length), 2);
    /// # Ok::<(), Box<dyn std::error::Error>>(())
    /// ```
    pub fn cursor_len(&self) -> CursorLen {
        self.kind.cursor_len()
    }
}

/// A paragraph, heading, or code block borrowed from its document.
pub struct TextBlock<'doc> {
    document: &'doc Document,
    node: &'doc Node,
}

impl Document {
    pub(super) fn subtree_cursor_len(&self, root: NodeId) -> usize {
        self.walk_with(vec![root], Walk::step)
            .filter_map(|visit| match visit {
                Walk::Node(node) => Some(usize::from(node.cursor_len())),
                Walk::EnterContainer(_) => None,
            })
            .sum()
    }
    /// Concatenate text and code in document order, including link labels and
    /// image descriptions. Explicit inline breaks yield newlines. Block boundaries,
    /// thematic breaks and raw HTML nodes contribute no characters.
    ///
    /// ```
    /// use stratalith_document::builder::{document, paragraph, strong, text};
    /// let doc = document([paragraph([text("oat "), strong([text("milk")])])])?;
    /// let block = doc.blocks()[0];
    /// let bold = doc.node(block).unwrap().children()[1];
    ///
    /// let paragraph_text = doc.text_content(block);
    /// let bold_text = doc.text_content(bold);
    ///
    /// assert_eq!(paragraph_text.as_deref(), Some("oat milk"));
    /// assert_eq!(bold_text.as_deref(), Some("milk"));
    /// # Ok::<(), Box<dyn std::error::Error>>(())
    /// ```
    pub fn text_content(&self, id: NodeId) -> Option<String> {
        self.node(id)?;
        let mut text = String::new();
        for node in self.walk_with(vec![id], WalkStep::Descend) {
            match node.kind() {
                NodeKind::Text(kind::Text(value))
                | NodeKind::Code(kind::Code(value))
                | NodeKind::CodeBlock(kind::CodeBlock { code: value, .. }) => text.push_str(value),
                NodeKind::SoftBreak(_) | NodeKind::HardBreak(_) => text.push('\n'),
                _ => {}
            }
        }
        Some(text)
    }

    /// Returns the start of the node in its text block with [`Affinity::Downstream`].
    /// An inline container starts before its children, even when empty. The
    /// block itself starts at zero. Images occupy one unit and their descendants
    /// have no position. Missing nodes return [`PositionError::NodeNotFound`].
    /// Image descendants and nodes outside text blocks return [`PositionError::NoCursorPosition`].
    ///
    /// ```
    /// use stratalith_document::builder::{document, paragraph, strong, text};
    /// let mut target = None;
    /// let mut bold = None;
    /// let doc = document([paragraph([
    ///     text("猫😀"), strong([text("abc").capture(&mut target)]).capture(&mut bold),
    /// ])])?;
    /// let block = doc.blocks()[0];
    ///
    /// let location = doc.offset_in_text_block(target.unwrap()).unwrap();
    /// let container = doc.offset_in_text_block(bold.unwrap()).unwrap();
    /// let start = doc.offset_in_text_block(block).unwrap();
    ///
    /// assert_eq!(location.block, block);
    /// assert_eq!(location.offset, 2);
    /// assert_eq!(location.affinity, stratalith_document::Affinity::Downstream);
    /// assert_eq!(container.block, block);
    /// assert_eq!(container.offset, location.offset);
    /// assert_eq!(start.block, block);
    /// assert_eq!(start.offset, 0);
    /// # Ok::<(), Box<dyn std::error::Error>>(())
    /// ```
    pub fn offset_in_text_block(&self, id: NodeId) -> Result<TextBlockPosition, PositionError> {
        let node = self.node(id).ok_or(PositionError::NodeNotFound(id))?;
        let block = std::iter::successors(Some(node), |node| self.node(node.parent()?))
            .find(|node| node.kind().is_text_block())
            .map(Node::id)
            .ok_or(PositionError::NoCursorPosition(id))?;
        let mut offset = 0;
        for visit in self.walk_with(vec![block], Walk::step) {
            if visit.id() == id {
                return Ok(TextBlockPosition {
                    block,
                    offset,
                    affinity: Affinity::Downstream,
                });
            }
            if let Walk::Node(node) = visit {
                offset += usize::from(node.cursor_len());
            }
        }
        Err(PositionError::NoCursorPosition(id))
    }

    /// Searches from `start` toward the root, including `start` itself.
    ///
    /// ```
    /// use stratalith_document::kind;
    /// use stratalith_document::builder::{document, paragraph, text};
    /// let mut leaf = None;
    /// let doc = document([paragraph([text("abc").capture(&mut leaf)])])?;
    ///
    /// let block = doc.find_ancestor_or_self(leaf.unwrap(), |node| node.is_kind(kind::Paragraph))?;
    ///
    /// assert_eq!(block.id(), doc.blocks()[0]);
    /// # Ok::<(), Box<dyn std::error::Error>>(())
    /// ```
    pub fn find_ancestor_or_self(
        &self,
        start: NodeId,
        predicate: impl Fn(&Node) -> bool,
    ) -> Result<&Node, DocumentError> {
        let mut node = self.node(start).ok_or(DocumentError::NodeNotFound(start))?;
        while !predicate(node) {
            let parent = node
                .parent()
                .ok_or(DocumentError::NoMatchingAncestor(start))?;
            node = self.live(parent);
        }
        Ok(node)
    }
}

impl<'doc> TextBlock<'doc> {
    /// One scalar per cursor unit. Atomic inlines occupy one object replacement character.
    ///
    /// ```
    /// use stratalith_document::{builder::*, TextBlock};
    /// let doc = document([paragraph([text("a"), strong([text("猫")])])])?;
    /// let block = TextBlock::new(&doc, doc.blocks()[0])?;
    ///
    /// let text = block.text_in_cursor_units();
    ///
    /// assert_eq!(text, "a猫");
    /// # Ok::<(), Box<dyn std::error::Error>>(())
    /// ```
    pub fn text_in_cursor_units(&self) -> String {
        let mut text = String::new();
        for leaf in self.cursor_walk() {
            match leaf.kind() {
                CursorKind::Text(kind::Text(s))
                | CursorKind::Code(kind::Code(s))
                | CursorKind::CodeBlock(kind::CodeBlock { code: s, .. }) => text.push_str(s),
                CursorKind::HardBreak(_) | CursorKind::SoftBreak(_) => text.push('\n'),
                CursorKind::Image(_)
                | CursorKind::InlineHtml(_)
                | CursorKind::ExtensionInline(_) => text.push('\u{fffc}'),
            }
        }
        text
    }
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
    pub fn new(document: &'doc Document, id: NodeId) -> Result<Self, PositionError> {
        let node = document.node(id).ok_or(PositionError::NodeNotFound(id))?;
        if !node.kind().is_text_block() {
            return Err(PositionError::NotTextBlock(id));
        }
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
    pub fn node(&self) -> &'doc Node {
        self.node
    }

    /// Yields nodes with a cursor length in document order. An image counts as one unit
    /// and its description is skipped. A code block yields itself.
    ///
    /// ```
    /// use stratalith_document::builder::{document, paragraph, strong, text};
    /// let mut first = None;
    /// let mut second = None;
    /// let doc = document([paragraph([
    ///     text("ab").capture(&mut first),
    ///     strong([text("猫").capture(&mut second)]),
    /// ])])?;
    /// let block = stratalith_document::TextBlock::new(&doc, doc.blocks()[0])?;
    ///
    /// let nodes: Vec<_> = block.cursor_walk()
    ///     .map(|node| node.id())
    ///     .collect();
    ///
    /// assert_eq!(nodes, [first.unwrap(), second.unwrap()]);
    /// # Ok::<(), Box<dyn std::error::Error>>(())
    /// ```
    ///
    /// ```compile_fail,E0599
    /// use stratalith_document::{Document, NodeId};
    /// fn walk(doc: &Document, unchecked: NodeId) {
    ///     let _ = doc.cursor_walk(unchecked);
    /// }
    /// ```
    pub fn cursor_walk(&self) -> impl Iterator<Item = CursorNode<'doc>> + use<'doc> {
        self.document
            .walk_with(vec![self.node.id()], Walk::step)
            .filter_map(|visit| match visit {
                Walk::Node(node) => Some(node),
                Walk::EnterContainer(_) => None,
            })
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
    pub fn cursor_len(&self) -> usize {
        self.document.subtree_cursor_len(self.node.id())
    }
}

#[cfg(test)]
mod tests {
    use crate::builder::{document, inline, paragraph, strong, text};
    use crate::kind;

    #[test]
    fn empty_nested_link_starts_after_preceding_image() {
        let mut link = None;
        let image = kind::Image {
            url: "cat.png".into(),
            title: None,
        };
        let empty_link = inline(
            kind::Link {
                url: "/".into(),
                title: None,
            },
            [],
        );
        let doc = document([paragraph([
            text("猫"),
            inline(image, [text("long description")]),
            strong([empty_link.capture(&mut link)]),
        ])])
        .unwrap();

        let start = doc.offset_in_text_block(link.unwrap()).unwrap();

        assert_eq!(start.block, doc.blocks()[0]);
        assert_eq!(start.offset, 2);
    }

    #[test]
    fn image_has_a_start_but_its_description_has_no_cursor_position() {
        let mut image = None;
        let mut description = None;
        let kind = kind::Image {
            url: "cat.png".into(),
            title: None,
        };
        let doc = document([paragraph([
            text("A"),
            inline(kind, [strong([text("cat")]).capture(&mut description)]).capture(&mut image),
        ])])
        .unwrap();

        let start = doc.offset_in_text_block(image.unwrap()).unwrap();
        let hidden = doc.offset_in_text_block(description.unwrap());

        assert_eq!(start.offset, 1);
        assert_eq!(
            hidden.err(),
            Some(crate::PositionError::NoCursorPosition(description.unwrap()))
        );
    }
}
