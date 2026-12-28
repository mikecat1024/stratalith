mod arena;
mod edit;
mod extract;
mod navigation;
pub use navigation::{CursorNode, TextBlock};

use crate::kind::TopLevelBlockKind;
use crate::{BlockKind, NodeKind};
use arena::NodeArena;
pub use arena::NodeId;

/// The block and inline tree shared by editor commands, renderers, and serializers.
///
/// For nested output such as HTML, follow [`Self::blocks`] and [`Node::children`]
/// to preserve containment. For a search such as collecting every heading,
/// [`Self::walk`] visits the entire tree in reading order, parent before child.
///
/// ```
/// use stratalith_document::builder::{document, paragraph, strong, text};
///
/// let (mut bold, mut content) = (None, None);
///
/// let doc = document([paragraph([
///     strong([text("Hello").capture(&mut content)]).capture(&mut bold),
/// ])]).unwrap();
///
/// assert_eq!(doc.node(bold.unwrap()).unwrap().children(), &[content.unwrap()]);
/// assert_eq!(doc.walk().count(), 3);
/// ```
///
/// Parent-child relationships cannot be changed through a borrowed node:
///
/// ```compile_fail
/// use stratalith_document::builder::{document, paragraph};
/// let doc = document([paragraph([])]).unwrap();
/// let id = doc.blocks()[0];
/// doc.node(id).unwrap().children.push(id);
/// ```
#[derive(Clone)]
pub struct Document {
    blocks: Vec<NodeId>,
    arena: NodeArena,
}

/// Inspect a node's [kind](Self::kind) to decide how to render its children.
/// For example, a strong inline wraps its children in bold formatting.
#[derive(Debug, Clone)]
pub struct Node {
    id: NodeId,
    parent: Option<NodeId>,
    kind: NodeKind,
    children: Vec<NodeId>,
}

impl Default for Document {
    fn default() -> Self {
        Self::new()
    }
}

enum WalkStep<T> {
    Descend(T),
    SkipChildren(T),
}

impl Document {
    pub fn new() -> Self {
        Self {
            blocks: Vec::new(),
            arena: NodeArena::default(),
        }
    }

    /// IDs of top-level blocks in document order.
    pub fn blocks(&self) -> &[NodeId] {
        &self.blocks
    }

    /// Looks up a live node in this document. Deleted IDs return None.
    pub fn node(&self, id: NodeId) -> Option<&Node> {
        self.arena.get(id)
    }

    /// IDs for new nodes in a transaction against this revision, in insertion order.
    /// Previewing them does not advance the document's allocator.
    ///
    /// ```
    /// use stratalith_document::{Document, Edit, Transaction, kind};
    /// let mut doc = Document::new();
    /// let id = doc.unissued_node_ids().next().unwrap();
    ///
    /// Transaction::new([Edit::InsertNode {
    ///     id, parent: None, index: 0, kind: kind::Paragraph.into(),
    /// }]).apply(&mut doc, None)?;
    ///
    /// assert_eq!(doc.blocks(), &[id]);
    /// # Ok::<(), Box<dyn std::error::Error>>(())
    /// ```
    pub fn unissued_node_ids(&self) -> impl Iterator<Item = NodeId> + use<> {
        self.arena.unissued_ids()
    }

    pub(crate) fn previously_issued(&self, id: NodeId) -> bool {
        self.arena.previously_issued(id)
    }

    /// Inserts a new top-level block with a fresh ID.
    pub(crate) fn insert_top_level_block(
        &mut self,
        index: usize,
        kind: impl Into<TopLevelBlockKind>,
    ) -> Result<NodeId, DocumentError> {
        validate_insertion_index(index, self.blocks.len())?;
        let block = BlockKind::from(kind.into());
        let id = self.allocate(None, block.into())?;
        self.blocks.insert(index, id);
        Ok(id)
    }

    /// On error, neither the document nor its ID allocation state is changed.
    pub(crate) fn insert_child(
        &mut self,
        parent: NodeId,
        index: usize,
        kind: NodeKind,
    ) -> Result<NodeId, DocumentError> {
        self.validate_node_placement(Some(parent), index, &kind)?;
        let id = self.allocate(Some(parent), kind)?;
        self.arena
            .get_mut(parent)
            .expect("parent exists")
            .children
            .insert(index, id);
        Ok(id)
    }

    fn validate_node_placement(
        &self,
        parent: Option<NodeId>,
        index: usize,
        kind: &NodeKind,
    ) -> Result<(), DocumentError> {
        let Some(parent) = parent else {
            if kind.is_top_level() {
                return validate_insertion_index(index, self.blocks.len());
            }
            return Err(if kind.is_block() {
                DocumentError::ListItemNeedsList
            } else {
                DocumentError::ExpectedRootBlock
            });
        };
        let node = self
            .node(parent)
            .ok_or(DocumentError::NodeNotFound(parent))?;
        if !node.kind.can_have_children() {
            return Err(DocumentError::CannotHaveChildren(parent));
        }
        let ancestors = std::iter::successors(Some(node), |n| n.parent.map(|id| self.live(id)));
        if !kind.can_be_placed_under(ancestors.map(Node::kind)) {
            return Err(DocumentError::InvalidChild { parent });
        }
        validate_insertion_index(index, node.children.len())
    }

    /// Removes a node and all its descendants, without reusing their IDs.
    pub(crate) fn remove_node(&mut self, id: NodeId) -> Result<(), DocumentError> {
        let node = self.node(id).ok_or(DocumentError::NodeNotFound(id))?;
        match node.parent {
            Some(parent) => self
                .arena
                .get_mut(parent)
                .expect("parent exists")
                .children
                .retain(|child| *child != id),
            None => self.blocks.retain(|block| *block != id),
        }
        let mut stack = vec![id];
        while let Some(id) = stack.pop() {
            let node = self
                .arena
                .remove(id)
                .expect("linked nodes exist in the arena");
            stack.extend(node.children);
        }
        Ok(())
    }

    /// Visits all nodes in document order using a depth-first preorder walk.
    ///
    /// ```
    /// use stratalith_document::builder::{document, paragraph, text};
    /// let doc = document([paragraph([text("hello")])])?;
    /// let root = doc.blocks()[0];
    /// let child = doc.node(root).unwrap().children()[0];
    ///
    /// let ids: Vec<_> = doc.walk().map(|node| node.id()).collect();
    ///
    /// assert_eq!(ids, [root, child]);
    /// # Ok::<(), Box<dyn std::error::Error>>(())
    /// ```
    pub fn walk(&self) -> impl Iterator<Item = &Node> {
        self.walk_with(
            self.blocks.iter().rev().copied().collect(),
            WalkStep::Descend,
        )
    }

    fn walk_with<'doc, T>(
        &'doc self,
        mut pending: Vec<NodeId>,
        mut visit: impl FnMut(&'doc Node) -> WalkStep<T> + 'doc,
    ) -> impl Iterator<Item = T> + 'doc {
        std::iter::from_fn(move || {
            let node = self.live(pending.pop()?);
            Some(match visit(node) {
                WalkStep::Descend(item) => {
                    pending.extend(node.children().iter().rev().copied());
                    item
                }
                WalkStep::SkipChildren(item) => item,
            })
        })
    }

    // Copies a node from an already valid tree into a matching ancestry.
    fn append_copy(
        &mut self,
        parent: Option<NodeId>,
        kind: NodeKind,
    ) -> Result<NodeId, DocumentError> {
        let id = self.allocate(parent, kind)?;
        match parent {
            Some(parent) => self.arena.get_mut(parent).unwrap().children.push(id),
            None => self.blocks.push(id),
        }
        Ok(id)
    }

    fn live(&self, id: NodeId) -> &Node {
        self.node(id).expect("node ID refers to a live node")
    }

    fn live_mut(&mut self, id: NodeId) -> &mut Node {
        self.arena
            .get_mut(id)
            .expect("node ID refers to a live node")
    }

    fn allocate(
        &mut self,
        parent: Option<NodeId>,
        kind: NodeKind,
    ) -> Result<NodeId, DocumentError> {
        self.arena.insert_with_new_id(|id| Node {
            id,
            parent,
            kind,
            children: Vec::new(),
        })
    }
}

fn validate_insertion_index(index: usize, len: usize) -> Result<(), DocumentError> {
    if index > len {
        return Err(DocumentError::InvalidIndex { index, len });
    }
    Ok(())
}

impl Node {
    pub fn id(&self) -> NodeId {
        self.id
    }

    pub fn parent(&self) -> Option<NodeId> {
        self.parent
    }

    pub fn kind(&self) -> &NodeKind {
        &self.kind
    }

    /// Compares the full node kind, including fields such as a heading's level.
    ///
    /// ```
    /// use stratalith_document::kind;
    /// use stratalith_document::{builder::{document, paragraph, text}};
    /// let doc = document([paragraph([text("abc")])])?;
    /// let block = doc.node(doc.blocks()[0]).unwrap();
    /// let inline = doc.node(block.children()[0]).unwrap();
    /// for (node, expected) in [(block, true), (inline, false)] {
    ///
    ///     let is_paragraph = node.is_kind(kind::Paragraph);
    ///
    ///     assert_eq!(is_paragraph, expected);
    /// }
    /// # Ok::<(), Box<dyn std::error::Error>>(())
    /// ```
    pub fn is_kind(&self, kind: impl Into<NodeKind>) -> bool {
        self.kind == kind.into()
    }

    pub fn children(&self) -> &[NodeId] {
        &self.children
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DocumentError {
    InvalidIndex { index: usize, len: usize },
    NodeNotFound(NodeId),
    NoMatchingAncestor(NodeId),
    CannotHaveChildren(NodeId),
    InvalidChild { parent: NodeId },
    ListItemNeedsList,
    ExpectedRootBlock,
    NodeUnavailable(NodeId),
    NodeIdExhausted,
}

impl std::fmt::Display for DocumentError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::InvalidIndex { index, len } => write!(f, "index {index} exceeds length {len}"),
            Self::NodeNotFound(id) => write!(f, "node {id:?} was not found"),
            Self::NoMatchingAncestor(id) => write!(f, "no matching node from {id:?} to the root"),
            Self::CannotHaveChildren(id) => write!(f, "node {id:?} cannot have children"),
            Self::InvalidChild { parent } => write!(f, "incompatible child for node {parent:?}"),
            Self::ListItemNeedsList => write!(f, "a list item must be a child of a list"),
            Self::ExpectedRootBlock => f.write_str("a document root must be a block"),
            Self::NodeIdExhausted => f.write_str("document node IDs exhausted"),
            Self::NodeUnavailable(id) => write!(f, "node {id:?} is unavailable for reuse"),
        }
    }
}

impl std::error::Error for DocumentError {}

#[cfg(test)]
impl Document {
    // Preorder and child counts describe the tree independently of allocation.
    fn tree_nodes(&self) -> impl Iterator<Item = (&NodeKind, usize)> {
        self.walk().map(|node| (node.kind(), node.children().len()))
    }
}

#[cfg(test)]
impl PartialEq for Document {
    fn eq(&self, other: &Self) -> bool {
        self.tree_nodes().eq(other.tree_nodes())
    }
}

#[cfg(test)]
impl std::fmt::Debug for Document {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_list().entries(self.tree_nodes()).finish()
    }
}

#[cfg(test)]
mod tests {
    use super::{Document, DocumentError, Node};
    use crate::builder::{
        block, document as build_document, emphasis, inline, paragraph, strong, text, text_block,
    };
    use crate::kind;
    use crate::{BlockKind, HeadingLevel, InlineKind, ListKind, NodeKind};
    use std::collections::HashSet;

    fn nested_document() -> Document {
        build_document([
            paragraph([strong([text("Hello "), emphasis([text("world")])])]),
            paragraph([text("Next paragraph")]),
        ])
        .unwrap()
    }

    fn assert_tree_integrity(document: &Document) {
        let nodes: Vec<_> = document.walk().collect();
        let ids: HashSet<_> = nodes.iter().map(|node| node.id()).collect();
        assert_eq!(nodes.len(), ids.len());
        assert_eq!(nodes.len(), document.arena.len());
        for node in nodes {
            assert_eq!(document.node(node.id()).unwrap().id(), node.id());
            for child in node.children() {
                assert_eq!(document.node(*child).unwrap().parent(), Some(node.id()));
            }
        }
        for root in document.blocks() {
            let node = document.node(*root).unwrap();
            assert_eq!(node.parent(), None);
            assert!(node.kind().is_block());
        }
    }

    #[test]
    fn arena_resolves_nodes_and_parent_child_links() {
        let mut document = build_document([paragraph([])]).unwrap();
        let paragraph = document.blocks()[0];

        let text = document
            .insert_child(paragraph, 0, kind::Text("Hello".into()).into())
            .unwrap();

        assert_eq!(document.blocks(), &[paragraph]);
        assert_eq!(document.node(paragraph).unwrap().children(), &[text]);
        assert_eq!(document.node(text).unwrap().parent(), Some(paragraph));
        assert_eq!(
            document.node(text).unwrap().kind(),
            &NodeKind::Text(kind::Text("Hello".into()))
        );
        assert_tree_integrity(&document);
    }

    #[test]
    fn walk_visits_nested_nodes_in_document_order() {
        let document = nested_document();

        let kinds: Vec<_> = document.walk().map(|node| node.kind().clone()).collect();

        assert_eq!(
            kinds,
            [
                NodeKind::Paragraph(kind::Paragraph),
                NodeKind::Strong(kind::Strong),
                NodeKind::Text(kind::Text("Hello ".into())),
                NodeKind::Emphasis(kind::Emphasis),
                NodeKind::Text(kind::Text("world".into())),
                NodeKind::Paragraph(kind::Paragraph),
                NodeKind::Text(kind::Text("Next paragraph".into())),
            ]
        );
        assert_tree_integrity(&document);
    }

    #[test]
    fn walk_follows_document_order_after_insertion() {
        let mut document = build_document([paragraph([])]).unwrap();
        let later = document.blocks()[0];
        let first = document.insert_top_level_block(0, kind::Paragraph).unwrap();
        let last_text = document
            .insert_child(first, 0, kind::Text("last".into()).into())
            .unwrap();

        let first_text = document
            .insert_child(first, 0, kind::Text("first".into()).into())
            .unwrap();

        assert_eq!(
            document.walk().map(Node::id).collect::<Vec<_>>(),
            [first, first_text, last_text, later]
        );
        assert_tree_integrity(&document);
    }

    #[test]
    fn removing_inline_deletes_descendants_and_unlinks_parent() {
        let mut document = nested_document();
        let paragraph = document.blocks()[0];
        let removed: Vec<_> = document.walk().skip(1).take(4).map(Node::id).collect();

        document.remove_node(removed[0]).unwrap();

        assert!(removed.iter().all(|id| document.node(*id).is_none()));
        assert!(document.node(paragraph).unwrap().children().is_empty());
        assert_eq!(document.walk().count(), 3);
        assert_tree_integrity(&document);
    }

    #[test]
    fn removing_block_deletes_descendants_without_reusing_ids() {
        let mut document = nested_document();
        let removed: Vec<_> = document.walk().take(5).map(Node::id).collect();
        let survivor = document.blocks()[1];

        document.remove_node(removed[0]).unwrap();
        let new = document.insert_top_level_block(0, kind::Paragraph).unwrap();

        assert!(removed.iter().all(|id| document.node(*id).is_none()));
        assert!(!removed.contains(&new));
        assert_eq!(document.blocks(), &[new, survivor]);
        assert_tree_integrity(&document);
    }

    #[test]
    fn repeated_replacement_reuses_capacity_and_invalidates_old_ids() {
        let mut document = build_document([paragraph([])]).unwrap();
        let mut current = document.blocks()[0];
        let capacity = document.arena.capacity();
        let mut deleted = Vec::new();

        for _ in 0..512 {
            document.remove_node(current).unwrap();
            deleted.push(current);
            current = document.insert_top_level_block(0, kind::Paragraph).unwrap();
        }

        assert_eq!(document.arena.capacity(), capacity);
        assert_eq!(document.arena.len(), 1);
        assert!(deleted.iter().all(|id| document.node(*id).is_none()));
        assert!(!deleted.contains(&current));
        assert_eq!(document.blocks(), &[current]);
        assert_tree_integrity(&document);
    }

    #[test]
    fn stale_id_cannot_remove_replacement_node() {
        let mut document = build_document([paragraph([])]).unwrap();
        let deleted = document.blocks()[0];
        document.remove_node(deleted).unwrap();
        let replacement = document.insert_top_level_block(0, kind::Paragraph).unwrap();

        let result = document.remove_node(deleted);

        assert_eq!(result, Err(DocumentError::NodeNotFound(deleted)));
        assert_eq!(document.blocks(), &[replacement]);
        assert!(document.node(replacement).is_some());
        assert_tree_integrity(&document);
    }

    #[test]
    fn deleted_parent_cannot_receive_children_after_replacement() {
        let mut document = build_document([paragraph([])]).unwrap();
        let deleted = document.blocks()[0];
        document.remove_node(deleted).unwrap();
        let replacement = document.insert_top_level_block(0, kind::Paragraph).unwrap();

        let result = document.insert_child(deleted, 0, kind::Strong.into());

        assert_eq!(result, Err(DocumentError::NodeNotFound(deleted)));
        assert!(document.node(replacement).unwrap().children().is_empty());
        assert_tree_integrity(&document);
    }

    #[test]
    fn code_block_rejects_children_without_allocating() {
        let kind = kind::CodeBlock {
            language: None,
            code: "fn main() {}".into(),
        };
        let mut document = build_document([block(kind, [])]).unwrap();
        let code = document.blocks()[0];
        let node_count = document.arena.len();

        let result = document.insert_child(code, 0, kind::Text("invalid".into()).into());

        assert_eq!(result, Err(DocumentError::CannotHaveChildren(code)));
        assert_eq!(document.arena.len(), node_count);
        assert_tree_integrity(&document);
    }

    #[test]
    fn text_rejects_children_without_allocating() {
        let mut leaf = None;
        let mut document = build_document([paragraph([text("leaf").capture(&mut leaf)])]).unwrap();
        let leaf = leaf.unwrap();
        let node_count = document.arena.len();

        let result = document.insert_child(leaf, 0, kind::Strong.into());

        assert_eq!(result, Err(DocumentError::CannotHaveChildren(leaf)));
        assert_eq!(document.arena.len(), node_count);
        assert_tree_integrity(&document);
    }

    #[test]
    fn deleted_parent_rejects_insertion_without_allocating() {
        let mut document = build_document([paragraph([])]).unwrap();
        let parent = document.blocks()[0];
        document.remove_node(parent).unwrap();
        let node_count = document.arena.len();

        let result = document.insert_child(parent, 0, kind::Strong.into());

        assert_eq!(result, Err(DocumentError::NodeNotFound(parent)));
        assert_eq!(document.arena.len(), node_count);
        assert_tree_integrity(&document);
    }

    #[test]
    fn invalid_block_index_does_not_allocate() {
        let mut document = Document::new();

        let result = document.insert_top_level_block(1, kind::Paragraph);

        assert_eq!(
            result,
            Err(DocumentError::InvalidIndex { index: 1, len: 0 })
        );
        assert!(document.arena.is_empty());
        assert_tree_integrity(&document);
    }

    #[test]
    fn invalid_inline_index_does_not_allocate() {
        let mut document = build_document([paragraph([])]).unwrap();
        let parent = document.blocks()[0];

        let result = document.insert_child(parent, 1, kind::Strong.into());

        assert_eq!(
            result,
            Err(DocumentError::InvalidIndex { index: 1, len: 0 })
        );
        assert_eq!(document.arena.len(), 1);
        assert_tree_integrity(&document);
    }

    #[test]
    fn removing_deleted_node_leaves_document_unchanged() {
        let mut document = nested_document();
        let root = document.blocks()[0];
        document.remove_node(root).unwrap();
        let remaining: Vec<_> = document.walk().map(Node::id).collect();

        let result = document.remove_node(root);

        assert_eq!(result, Err(DocumentError::NodeNotFound(root)));
        assert_eq!(document.walk().map(Node::id).collect::<Vec<_>>(), remaining);
        assert_tree_integrity(&document);
    }

    #[test]
    fn heading_link_and_unicode_text_are_preserved() {
        let (mut link, mut content) = (None, None);
        let heading: BlockKind = kind::Heading {
            level: HeadingLevel::H2,
        }
        .into();
        let link_kind: InlineKind = kind::Link {
            url: "https://example.com".into(),
            title: Some("Example".into()),
        }
        .into();

        let document = build_document([text_block(
            heading.clone(),
            [
                inline(link_kind.clone(), [text("Hello🦀").capture(&mut content)])
                    .capture(&mut link),
            ],
        )])
        .unwrap();

        assert_eq!(
            document.node(document.blocks()[0]).unwrap().kind(),
            &NodeKind::from(heading)
        );
        assert_eq!(
            document.node(link.unwrap()).unwrap().kind(),
            &NodeKind::from(link_kind)
        );
        assert_eq!(
            document.node(content.unwrap()).unwrap().kind(),
            &NodeKind::Text(kind::Text("Hello🦀".into()))
        );
        assert_tree_integrity(&document);
    }

    #[test]
    fn code_block_does_not_end_walk_before_later_blocks() {
        let mut content = None;
        let document = build_document([
            block(
                kind::CodeBlock {
                    language: None,
                    code: "code".into(),
                },
                [],
            ),
            paragraph([text("Next").capture(&mut content)]),
        ])
        .unwrap();
        let (code, paragraph) = (document.blocks()[0], document.blocks()[1]);

        let ids: Vec<_> = document.walk().map(Node::id).collect();

        assert_eq!(ids, [code, paragraph, content.unwrap()]);
        assert_tree_integrity(&document);
    }

    #[test]
    fn walk_visits_quotes_and_nested_lists_in_document_order() {
        let (mut list, mut item, mut first, mut content, mut next) = (None, None, None, None, None);
        let (mut nested, mut nested_item, mut nested_quote, mut code) = (None, None, None, None);
        let list_kind: BlockKind = kind::List {
            kind: ListKind::Ordered { start: 3 },
            tight: false,
        }
        .into();
        let nested_kind: BlockKind = kind::List {
            kind: ListKind::Bullet,
            tight: true,
        }
        .into();
        let quoted_code = block(
            kind::BlockQuote,
            [block(
                kind::CodeBlock {
                    language: Some("rust".into()),
                    code: "let x = 1;".into(),
                },
                [],
            )
            .capture(&mut code)],
        )
        .capture(&mut nested_quote);
        let nested_list = block(
            nested_kind.clone(),
            [block(kind::ListItem, [quoted_code]).capture(&mut nested_item)],
        )
        .capture(&mut nested);
        let list_tree = block(
            list_kind.clone(),
            [
                block(
                    kind::ListItem,
                    [
                        paragraph([text("first").capture(&mut content)]).capture(&mut first),
                        nested_list,
                    ],
                )
                .capture(&mut item),
                block(kind::ListItem, []).capture(&mut next),
            ],
        )
        .capture(&mut list);
        let document = build_document([
            block(kind::BlockQuote, [list_tree]),
            block(kind::ThematicBreak, []),
        ])
        .unwrap();
        let (quote, last) = (document.blocks()[0], document.blocks()[1]);

        let ids: Vec<_> = document.walk().map(Node::id).collect();

        assert_eq!(
            ids,
            [
                quote,
                list.unwrap(),
                item.unwrap(),
                first.unwrap(),
                content.unwrap(),
                nested.unwrap(),
                nested_item.unwrap(),
                nested_quote.unwrap(),
                code.unwrap(),
                next.unwrap(),
                last
            ]
        );
        assert_eq!(document.blocks(), &[quote, last]);
        assert_eq!(
            document.node(list.unwrap()).unwrap().kind(),
            &NodeKind::from(list_kind)
        );
        assert_eq!(
            document.node(nested.unwrap()).unwrap().kind(),
            &NodeKind::from(nested_kind)
        );
        assert_tree_integrity(&document);
    }

    #[test]
    fn removing_nested_block_deletes_subtree_and_unlinks_container() {
        let (mut nested, mut removed_paragraph, mut content, mut survivor) =
            (None, None, None, None);
        let mut document = build_document([block(
            kind::BlockQuote,
            [
                block(
                    kind::BlockQuote,
                    [paragraph([text("nested").capture(&mut content)])
                        .capture(&mut removed_paragraph)],
                )
                .capture(&mut nested),
                paragraph([]).capture(&mut survivor),
            ],
        )])
        .unwrap();
        let quote = document.blocks()[0];
        let (nested, survivor) = (nested.unwrap(), survivor.unwrap());

        document.remove_node(nested).unwrap();

        assert_eq!(document.node(quote).unwrap().children(), &[survivor]);
        assert!(document.node(nested).is_none());
        assert!(document.node(removed_paragraph.unwrap()).is_none());
        assert!(document.node(content.unwrap()).is_none());
        assert_eq!(
            document.walk().map(Node::id).collect::<Vec<_>>(),
            [quote, survivor]
        );
        assert_tree_integrity(&document);
    }

    #[test]
    fn incompatible_children_are_rejected_without_changing_document() {
        let cases: [(BlockKind, NodeKind); 6] = [
            (kind::BlockQuote.into(), NodeKind::from(kind::Strong)),
            (kind::BlockQuote.into(), NodeKind::from(kind::ListItem)),
            (
                kind::List {
                    kind: ListKind::Bullet,
                    tight: true,
                }
                .into(),
                NodeKind::from(kind::Paragraph),
            ),
            (
                kind::List {
                    kind: ListKind::Ordered { start: 0 },
                    tight: false,
                }
                .into(),
                NodeKind::from(kind::Strong),
            ),
            (kind::Paragraph.into(), NodeKind::from(kind::BlockQuote)),
            (
                kind::Heading {
                    level: HeadingLevel::H6,
                }
                .into(),
                NodeKind::from(kind::Paragraph),
            ),
        ];
        for (parent_kind, child_kind) in cases {
            let mut parent = None;
            let mut document = build_document([block(
                kind::List {
                    kind: ListKind::Bullet,
                    tight: true,
                },
                [block(
                    kind::ListItem,
                    [block(parent_kind, []).capture(&mut parent)],
                )],
            )])
            .unwrap();
            let parent = parent.unwrap();
            let before: Vec<_> = document.walk().map(Node::id).collect();
            let capacity = document.arena.capacity();

            let result = document.insert_child(parent, 0, child_kind);

            assert_eq!(result, Err(DocumentError::InvalidChild { parent }));
            assert!(document.node(parent).unwrap().children().is_empty());
            assert_eq!(document.walk().map(Node::id).collect::<Vec<_>>(), before);
            assert_eq!(document.arena.capacity(), capacity);
            assert_tree_integrity(&document);
        }
    }

    #[test]
    fn inline_containers_reject_block_children() {
        let containers: [InlineKind; 4] = [
            kind::Strong.into(),
            kind::Emphasis.into(),
            kind::Link {
                url: "/".into(),
                title: None,
            }
            .into(),
            kind::Image {
                url: "/image.png".into(),
                title: None,
            }
            .into(),
        ];
        for kind in containers {
            let mut parent = None;
            let mut document =
                build_document([paragraph([inline(kind, []).capture(&mut parent)])]).unwrap();
            let parent = parent.unwrap();

            let result = document.insert_child(parent, 0, kind::Paragraph.into());

            assert_eq!(result, Err(DocumentError::InvalidChild { parent }));
            assert!(document.node(parent).unwrap().children().is_empty());
            assert_tree_integrity(&document);
        }
    }

    #[test]
    fn list_item_rejects_inline_and_list_item_children() {
        let children = [
            NodeKind::from(kind::Text("invalid".into())),
            NodeKind::from(kind::ListItem),
        ];
        for child in children {
            let mut parent = None;
            let mut document = build_document([block(
                kind::List {
                    kind: ListKind::Bullet,
                    tight: true,
                },
                [block(kind::ListItem, []).capture(&mut parent)],
            )])
            .unwrap();
            let parent = parent.unwrap();

            let result = document.insert_child(parent, 0, child);

            assert_eq!(result, Err(DocumentError::InvalidChild { parent }));
            assert!(document.node(parent).unwrap().children().is_empty());
            assert_eq!(document.arena.len(), 2);
            assert_tree_integrity(&document);
        }
    }

    #[test]
    fn list_item_cannot_be_a_root() {
        let item = block(kind::ListItem, []);

        let result = build_document([item]);

        assert_eq!(result, Err(DocumentError::ListItemNeedsList));
    }

    #[test]
    fn child_block_insertion_respects_index_and_rejects_invalid_index() {
        let mut last = None;
        let mut document =
            build_document([block(kind::BlockQuote, [paragraph([]).capture(&mut last)])]).unwrap();
        let quote = document.blocks()[0];
        let first = document
            .insert_child(quote, 0, kind::ThematicBreak.into())
            .unwrap();

        let result = document.insert_child(quote, 3, kind::Paragraph.into());

        assert_eq!(
            result,
            Err(DocumentError::InvalidIndex { index: 3, len: 2 })
        );
        assert_eq!(
            document.node(quote).unwrap().children(),
            &[first, last.unwrap()]
        );
        assert_tree_integrity(&document);
    }

    #[test]
    fn deleted_block_container_rejects_child_after_replacement() {
        let mut document = build_document([block(kind::BlockQuote, [])]).unwrap();
        let deleted = document.blocks()[0];
        document.remove_node(deleted).unwrap();
        let replacement = document
            .insert_top_level_block(0, kind::BlockQuote)
            .unwrap();

        let result = document.insert_child(deleted, 0, kind::Paragraph.into());

        assert_eq!(result, Err(DocumentError::NodeNotFound(deleted)));
        assert!(document.node(replacement).unwrap().children().is_empty());
        assert_tree_integrity(&document);
    }

    #[test]
    fn new_block_leaves_and_heading_levels_preserve_content() {
        let kinds: [BlockKind; 4] = [
            kind::Heading {
                level: HeadingLevel::H5,
            }
            .into(),
            kind::Heading {
                level: HeadingLevel::H6,
            }
            .into(),
            kind::ThematicBreak.into(),
            kind::BlockHtml("<section>raw</section>\n".into()).into(),
        ];
        let document = build_document(kinds.iter().cloned().map(|kind| block(kind, []))).unwrap();

        assert_eq!(
            document
                .walk()
                .map(|node| node.kind().clone())
                .collect::<Vec<_>>(),
            kinds.into_iter().map(NodeKind::from).collect::<Vec<_>>()
        );
        assert_tree_integrity(&document);
    }

    #[test]
    fn block_leaves_reject_block_and_inline_children() {
        let kinds: [BlockKind; 3] = [
            kind::ThematicBreak.into(),
            kind::BlockHtml("<hr>".into()).into(),
            kind::CodeBlock {
                language: None,
                code: "code".into(),
            }
            .into(),
        ];
        for kind in kinds {
            let mut document = build_document([block(kind, [])]).unwrap();
            let parent = document.blocks()[0];

            let block = document.insert_child(parent, 0, kind::Paragraph.into());
            let inline = document.insert_child(parent, 0, kind::Strong.into());

            assert_eq!(block, Err(DocumentError::CannotHaveChildren(parent)));
            assert_eq!(inline, Err(DocumentError::CannotHaveChildren(parent)));
            assert!(document.node(parent).unwrap().children().is_empty());
            assert_tree_integrity(&document);
        }
    }

    #[test]
    fn inline_leaves_preserve_content_and_reject_children() {
        let kinds: [InlineKind; 5] = [
            kind::Text("text".into()).into(),
            kind::Code("a < b".into()).into(),
            kind::SoftBreak.into(),
            kind::HardBreak.into(),
            kind::InlineHtml("<br>".into()).into(),
        ];
        for kind in kinds {
            let mut parent = None;
            let mut document =
                build_document([paragraph([inline(kind.clone(), []).capture(&mut parent)])])
                    .unwrap();
            let parent = parent.unwrap();

            let inline = document.insert_child(parent, 0, kind::Emphasis.into());
            let block = document.insert_child(parent, 0, kind::Paragraph.into());

            assert_eq!(inline, Err(DocumentError::CannotHaveChildren(parent)));
            assert_eq!(block, Err(DocumentError::CannotHaveChildren(parent)));
            assert_eq!(document.node(parent).unwrap().kind(), &NodeKind::from(kind));
            assert!(document.node(parent).unwrap().children().is_empty());
            assert_tree_integrity(&document);
        }
    }

    #[test]
    fn image_preserves_title_and_formatted_description_inside_link() {
        let (mut image, mut formatted, mut description) = (None, None, None);
        let link_kind: InlineKind = kind::Link {
            url: "/target".into(),
            title: None,
        }
        .into();
        let image_kind: InlineKind = kind::Image {
            url: "/image.png".into(),
            title: Some("Title".into()),
        }
        .into();
        let formatted_description =
            emphasis([text("Description").capture(&mut description)]).capture(&mut formatted);

        let document = build_document([paragraph([inline(
            link_kind,
            [inline(image_kind.clone(), [formatted_description]).capture(&mut image)],
        )])])
        .unwrap();

        let (image, formatted) = (image.unwrap(), formatted.unwrap());
        assert_eq!(
            document.node(image).unwrap().kind(),
            &NodeKind::from(image_kind)
        );
        assert_eq!(document.node(image).unwrap().children(), &[formatted]);
        assert_eq!(
            document.node(formatted).unwrap().children(),
            &[description.unwrap()]
        );
        assert_tree_integrity(&document);
    }

    #[test]
    fn link_rejects_nested_link_through_formatting() {
        for nested_depth in 0..3 {
            let link_kind: InlineKind = kind::Link {
                url: "/target".into(),
                title: None,
            }
            .into();
            let mut link = None;
            let mut document =
                build_document([paragraph(
                    [inline(link_kind.clone(), []).capture(&mut link)],
                )])
                .unwrap();
            let mut parent = link.unwrap();
            for _ in 0..nested_depth {
                parent = document
                    .insert_child(parent, 0, kind::Strong.into())
                    .unwrap();
            }
            let before = document.arena.len();

            let result = document.insert_child(parent, 0, link_kind.into());

            assert_eq!(result, Err(DocumentError::InvalidChild { parent }));
            assert_eq!(document.arena.len(), before);
            assert!(document.node(parent).unwrap().children().is_empty());
            assert_tree_integrity(&document);
        }
    }

    #[test]
    fn image_description_allows_link_inside_outer_link() {
        let mut formatted = None;
        let link_kind: InlineKind = kind::Link {
            url: "/target".into(),
            title: None,
        }
        .into();
        let image_kind: InlineKind = kind::Image {
            url: "/image.png".into(),
            title: None,
        }
        .into();
        let mut document = build_document([paragraph([inline(
            link_kind.clone(),
            [inline(image_kind, [emphasis([]).capture(&mut formatted)])],
        )])])
        .unwrap();
        let parent = formatted.unwrap();

        let inner = document.insert_child(parent, 0, link_kind.into()).unwrap();

        assert_eq!(document.node(inner).unwrap().parent(), Some(parent));
        assert_tree_integrity(&document);
    }
}
