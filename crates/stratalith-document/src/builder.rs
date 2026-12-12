//! Assemble a new document when importing structured content or preparing a test fixture.
//! Use [`block()`] for containers such as lists, [`text_block`] for headings with
//! inline content, and [`paragraph`] for ordinary prose. Supply children in reading order.
//!
//! If a later command needs to address a particular item or word, capture its
//! ID during construction. Here the item and the word “milk” can both be
//! looked up directly after the shopping list has been built.
//!
//! ```
//! use stratalith_document::kind;
//! use stratalith_document::builder::{block, document, paragraph, strong, text};
//! use stratalith_document::{ListKind, NodeKind};
//!
//! let mut item = None;
//! let mut word = None;
//!
//! let doc = document([block(
//!     kind::List { kind: ListKind::Bullet, tight: true },
//!     [block(kind::ListItem, [paragraph([
//!         text("Buy "),
//!         strong([text("milk").capture(&mut word)]),
//!     ])]).capture(&mut item)],
//! )])?;
//!
//! let item = doc.node(item.unwrap()).unwrap();
//! let word = doc.node(word.unwrap()).unwrap();
//! assert_eq!(item.parent(), Some(doc.blocks()[0]));
//! assert_eq!(word.kind(), &NodeKind::from(kind::Text("milk".into())));
//! # Ok::<(), stratalith_document::DocumentError>(())
//! ```

use crate::kind;
use crate::{BlockKind, Document, DocumentError, InlineKind, NodeId, NodeKind};

/// A node whose ID can be captured when the document is built.
pub struct NodeBuilder<'a, Kind> {
    kind: Kind,
    children: Vec<NodeBuilder<'a, NodeKind>>,
    capture: Option<&'a mut Option<NodeId>>,
}

impl<'a, Kind> NodeBuilder<'a, Kind> {
    fn new<ChildKind: Into<NodeKind>>(
        kind: Kind,
        children: impl IntoIterator<Item = NodeBuilder<'a, ChildKind>>,
    ) -> Self {
        Self {
            kind,
            children: children
                .into_iter()
                .map(|child| NodeBuilder {
                    kind: child.kind.into(),
                    children: child.children,
                    capture: child.capture,
                })
                .collect(),
            capture: None,
        }
    }

    /// Writes this node's ID to `output` only if the whole document builds.
    ///
    /// ```
    /// use stratalith_document::builder::{document, paragraph};
    /// let mut id = None;
    ///
    /// let doc = document([paragraph([]).capture(&mut id)])?;
    ///
    /// assert_eq!(id, Some(doc.blocks()[0]));
    /// # Ok::<(), stratalith_document::DocumentError>(())
    /// ```
    pub fn capture(mut self, output: &'a mut Option<NodeId>) -> Self {
        self.capture = Some(output);
        self
    }
}

/// Group blocks inside a list item or quote. Pass `[]` for a leaf block,
/// such as a thematic break.
///
/// ```
/// use stratalith_document::kind;
/// use stratalith_document::builder::*;
/// let quote = block(kind::BlockQuote, [paragraph([text("Ship it.")])]);
/// let doc = document([quote])?;
/// assert_eq!(doc.node(doc.blocks()[0]).unwrap().children().len(), 1);
/// # Ok::<(), stratalith_document::DocumentError>(())
/// ```
pub fn block<'a>(
    kind: impl Into<BlockKind>,
    children: impl IntoIterator<Item = NodeBuilder<'a, BlockKind>>,
) -> NodeBuilder<'a, BlockKind> {
    NodeBuilder::new(kind.into(), children)
}

/// Build a heading when importing a title that may contain formatted words.
///
/// ```
/// use stratalith_document::kind;
/// use stratalith_document::{builder::*, HeadingLevel};
/// let heading = kind::Heading { level: HeadingLevel::H2 };
///
/// let title = text_block(heading, [text("Shopping")]);
///
/// let doc = document([title])?;
/// assert_eq!(stratalith_document::TextBlock::new(&doc, doc.blocks()[0])?.cursor_len(), 8);
/// # Ok::<(), Box<dyn std::error::Error>>(())
/// ```
pub fn text_block<'a>(
    kind: impl Into<BlockKind>,
    children: impl IntoIterator<Item = NodeBuilder<'a, InlineKind>>,
) -> NodeBuilder<'a, BlockKind> {
    NodeBuilder::new(kind.into(), children)
}

/// Build an inline with attributes, such as a link around its display text,
/// or pass `[]` for a leaf such as a hard break.
///
/// ```
/// use stratalith_document::kind;
/// use stratalith_document::builder::*;
/// let target = kind::Link { url: "/guide".into(), title: None };
///
/// let link = inline(target, [text("Guide")]);
///
/// let doc = document([paragraph([link])])?;
/// assert_eq!(stratalith_document::TextBlock::new(&doc, doc.blocks()[0])?.cursor_len(), 5);
/// # Ok::<(), Box<dyn std::error::Error>>(())
/// ```
pub fn inline<'a>(
    kind: impl Into<InlineKind>,
    children: impl IntoIterator<Item = NodeBuilder<'a, InlineKind>>,
) -> NodeBuilder<'a, InlineKind> {
    NodeBuilder::new(kind.into(), children)
}

pub fn paragraph<'a>(
    children: impl IntoIterator<Item = NodeBuilder<'a, InlineKind>>,
) -> NodeBuilder<'a, BlockKind> {
    text_block(kind::Paragraph, children)
}

pub fn strong<'a>(
    children: impl IntoIterator<Item = NodeBuilder<'a, InlineKind>>,
) -> NodeBuilder<'a, InlineKind> {
    inline(kind::Strong, children)
}

pub fn emphasis<'a>(
    children: impl IntoIterator<Item = NodeBuilder<'a, InlineKind>>,
) -> NodeBuilder<'a, InlineKind> {
    inline(kind::Emphasis, children)
}

/// Empty strings produce a node, and adjacent text nodes stay separate.
pub fn text<'a>(value: impl Into<String>) -> NodeBuilder<'a, InlineKind> {
    inline(kind::Text(value.into()), [])
}

/// Builds a new document in the supplied order without normalizing its nodes.
///
/// Checks parent-child relationships and nested links during insertion.
/// On failure, captured ID outputs are unchanged.
///
/// ```compile_fail,E0271
/// use stratalith_document::builder::{document, text};
///
/// let _ = document([text("inline")]);
/// ```
pub fn document<'a>(
    blocks: impl IntoIterator<Item = NodeBuilder<'a, BlockKind>>,
) -> Result<Document, DocumentError> {
    let mut build = Build {
        document: Document::new(),
        captures: Vec::new(),
    };
    build.insert_nodes(blocks, |document, index, kind| {
        let kind = kind::TopLevelBlockKind::try_from(kind)
            .map_err(|_| DocumentError::ListItemNeedsList)?;
        document.insert_top_level_block(index, kind)
    })?;
    for (output, id) in build.captures {
        *output = Some(id);
    }
    Ok(build.document)
}

struct Build<'a> {
    document: Document,
    captures: Vec<(&'a mut Option<NodeId>, NodeId)>,
}

impl<'a> Build<'a> {
    fn insert_nodes<Kind>(
        &mut self,
        nodes: impl IntoIterator<Item = NodeBuilder<'a, Kind>>,
        insert: impl Fn(&mut Document, usize, Kind) -> Result<NodeId, DocumentError>,
    ) -> Result<(), DocumentError> {
        for (index, node) in nodes.into_iter().enumerate() {
            let id = insert(&mut self.document, index, node.kind)?;
            if let Some(output) = node.capture {
                self.captures.push((output, id));
            }
            self.insert_children(id, node.children)?;
        }
        Ok(())
    }

    fn insert_children(
        &mut self,
        parent: NodeId,
        children: Vec<NodeBuilder<'a, NodeKind>>,
    ) -> Result<(), DocumentError> {
        self.insert_nodes(children, |document, index, kind| {
            document.insert_child(parent, index, kind)
        })
    }
}

#[cfg(test)]
mod tests {
    use super::{block, document, emphasis, inline, paragraph, strong, text};
    use crate::{DocumentError, ListKind, NodeKind, kind};

    #[test]
    fn builds_nested_blocks_and_preserves_inline_order_and_captured_ids() {
        let mut item = None;
        let mut empty = None;
        let mut word = None;
        let tree = [block(
            kind::List {
                kind: ListKind::Bullet,
                tight: true,
            },
            [block(
                kind::ListItem,
                [paragraph([
                    text("").capture(&mut empty),
                    strong([emphasis([text("€😀").capture(&mut word)])]),
                ])],
            )
            .capture(&mut item)],
        )];

        let doc = document(tree).unwrap();

        let list = doc.blocks()[0];
        let item = item.unwrap();
        let empty = empty.unwrap();
        let word = word.unwrap();
        assert_eq!(doc.node(list).unwrap().children(), &[item]);
        assert_eq!(doc.node(item).unwrap().parent(), Some(list));
        assert_eq!(
            doc.node(empty).unwrap().kind(),
            &NodeKind::Text(kind::Text(String::new()))
        );
        assert_eq!(
            doc.node(word).unwrap().kind(),
            &NodeKind::Text(kind::Text("€😀".into()))
        );
        let ids: Vec<_> = doc.walk().map(|node| node.id()).collect();
        assert_eq!(ids[3], empty);
        assert_eq!(ids[6], word);
        assert_eq!(ids.len(), 7);
    }

    #[test]
    fn invalid_descendant_leaves_all_capture_outputs_unchanged() {
        let original = document([paragraph([])]).unwrap();
        let existing = original.blocks()[0];
        let (mut root, mut child) = (None, Some(existing));
        let tree = [paragraph([
            inline(kind::Text("leaf".into()), [text("invalid")]).capture(&mut child)
        ])
        .capture(&mut root)];

        let result = document(tree);

        assert!(matches!(result, Err(DocumentError::CannotHaveChildren(_))));
        assert_eq!(root, None);
        assert_eq!(child, Some(existing));
    }

    #[test]
    fn nested_links_are_rejected_through_formatting() {
        let link = || kind::Link {
            url: "/".into(),
            title: None,
        };
        let tree = [paragraph([inline(
            link(),
            [strong([inline(link(), [text("nested")])])],
        )])];

        let result = document(tree);

        assert!(matches!(result, Err(DocumentError::InvalidChild { .. })));
    }
}
