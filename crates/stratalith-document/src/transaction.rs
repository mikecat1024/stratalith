mod projection;
use crate::{Affinity, BlockSpan, Document, NodeId, PositionError, TextBlockPosition};
pub use projection::ProjectedDocument;

/// A document change within a [`Transaction`]. Coordinates refer to the tree
/// produced by the preceding edits in that transaction.
///
/// ```
/// use stratalith_document::{builder, Affinity, TextBlockPosition, Edit, HeadingLevel, BlockSpan, Transaction};
/// let mut doc = builder::document([builder::paragraph([builder::text("# Title")])])?;
/// let block = doc.blocks()[0];
/// let at = |offset| TextBlockPosition { block, offset, affinity: Affinity::Downstream };
/// let edits = [
///     Edit::Delete(BlockSpan::new(at(0), at(2))),
///     Edit::SetHeading { block, level: HeadingLevel::H1 },
/// ];
/// let mut selection = BlockSpan::caret(at(7));
///
/// Transaction::new(edits).apply(&mut doc, Some(&mut selection))?;
///
/// assert_eq!(selection.focus(), at(5));
/// # Ok::<(), Box<dyn std::error::Error>>(())
/// ```
pub enum Edit {
    /// Insert a childless node with a fresh ID or move a node removed earlier
    /// in this transaction. IDs retired by an earlier transaction are rejected.
    /// Subsequent edits can address it as a parent.
    InsertNode {
        id: NodeId,
        parent: Option<NodeId>,
        index: usize,
        kind: crate::NodeKind,
    },
    /// Remove the subtree. Reinserting a retired ID in the same transaction
    /// preserves references to that node.
    RemoveNode(NodeId),
    /// Move consecutive sibling blocks before a gap in the original sibling list.
    /// Gaps within or immediately beside the range leave it in place.
    MoveBlocks {
        first: NodeId,
        count: usize,
        gap: usize,
    },
    /// Move the item and its descendants to a gap in the destination list,
    /// measured before removal. An emptied source list is removed.
    MoveListItem {
        item: NodeId,
        list: NodeId,
        gap: usize,
    },
    /// Move an item and its descendants to a top-level gap measured before
    /// removal, keeping the list marker and joining a compatible neighbor.
    MoveListItemToRoot {
        item: NodeId,
        gap: usize,
    },
    /// Append an item and its subtree under a parent item, creating a child list if needed.
    NestListItem {
        item: NodeId,
        parent: NodeId,
    },
    /// Update a block or inline extension without changing its identity or cursor length.
    SetExtensionData {
        block: NodeId,
        data: String,
    },
    /// Insert into the text or inline context selected by affinity.
    InsertText {
        at: TextBlockPosition,
        text: String,
    },
    /// Insert an inline hard break, or a literal newline in a code block.
    InsertHardBreak(TextBlockPosition),
    /// Replace the contents of one text leaf or code block, retaining its ID.
    ReplaceNodeText {
        node: NodeId,
        text: String,
    },
    IndentListItem(NodeId),
    OutdentListItem(NodeId),
    /// Rejoin a split list item to its previous sibling, including trailing blocks.
    /// `depth` counts split inline nodes along the seam, including the leaf.
    JoinListItem {
        item: NodeId,
        depth: usize,
    },
    /// Delete between either ordering of endpoints. Across blocks, retain the
    /// start block and append the surviving suffix. When one endpoint is in
    /// code and the other in rich text, keep the surviving blocks separate.
    Delete(BlockSpan),
    /// Split the paragraph at the given block offset.
    /// The content before the offset stays in the original paragraph, which
    /// keeps its ID. The rest moves into a new paragraph immediately after it.
    /// For example, `abc|def` becomes two paragraphs, `abc` and `def`.
    SplitParagraph(TextBlockPosition),
    SplitBlock {
        at: TextBlockPosition,
        placement: SplitPlacement,
    },
    LiftFromQuote(NodeId),
    UnwrapListItem(NodeId),
    SetHeading {
        block: NodeId,
        level: crate::HeadingLevel,
    },
    SetParagraph(NodeId),
    ConvertToCodeBlock(NodeId),
    SetCodeLanguage {
        block: NodeId,
        language: Option<String>,
    },
    WrapInQuote(NodeId),
    WrapInList {
        block: NodeId,
        list: ListTarget,
    },
    InsertParagraphBefore {
        block: NodeId,
        outside_quote: bool,
    },
    InsertThematicBreakBefore(NodeId),
    ReplaceEmptyBlockWithParagraph(NodeId),
    Format {
        block: NodeId,
        range: std::ops::Range<usize>,
        style: crate::InlineFormat,
    },
    /// Remove a style when every selected character has it. Otherwise apply
    /// it to the remaining text, retaining links and the other inline styles.
    /// The selection must contain only text or code in one heading or paragraph.
    ToggleFormat {
        target: BlockSpan,
        style: crate::InlineFormat,
    },
    Link {
        target: BlockSpan,
        url: String,
    },
    /// Link an unlinked selection, or update the whole link containing it.
    /// A missing URL unwraps the existing link. A range crossing a link
    /// boundary is rejected so adjacent destinations cannot be lost.
    SetLink {
        target: BlockSpan,
        url: Option<String>,
    },
    /// Insert the fragment at the selection. A position beyond the replaced
    /// range follows the original suffix even when it moves to a separate block.
    ///
    /// ```
    /// use stratalith_document::kind;
    /// use stratalith_document::{builder::*, Affinity, TextBlockPosition, Edit, HeadingLevel, BlockSpan, Transaction};
    /// let mut doc = document([paragraph([text("abc")])])?;
    /// let at = |offset| TextBlockPosition { block: doc.blocks()[0], offset, affinity: Affinity::Downstream };
    /// let start = at(0);
    /// let suffix = at(2);
    /// let fragment = document([
    ///     text_block(kind::Heading { level: HeadingLevel::H1 }, [text("first")]),
    ///     text_block(kind::Heading { level: HeadingLevel::H2 }, [text("last")]),
    /// ])?;
    /// let edit = Edit::InsertFragment { target: BlockSpan::caret(start), fragment };
    /// let upstream = TextBlockPosition { affinity: Affinity::Upstream, ..start };
    /// let mut mapped = BlockSpan::new(upstream, suffix);
    ///
    /// Transaction::new([edit]).apply(&mut doc, Some(&mut mapped))?;
    ///
    /// assert_eq!(mapped.anchor().block, doc.blocks()[0]);
    /// assert_eq!(mapped.focus(), TextBlockPosition { block: doc.blocks()[2], ..suffix });
    /// # Ok::<(), Box<dyn std::error::Error>>(())
    /// ```
    InsertFragment {
        target: BlockSpan,
        fragment: Document,
    },
    SplitCodeBlock(BlockSpan),
    /// Append the right paragraph's content to the left and remove the right
    /// paragraph. Both must have the same parent (or both be top-level), and
    /// `right` must immediately follow `left`. The left paragraph keeps its ID.
    /// For example, `abc` and `def` become `abcdef`.
    JoinParagraphs {
        left: NodeId,
        right: NodeId,
    },
}

/// Placement of the paragraph created by splitting an inline-content block.
pub enum SplitPlacement {
    Sibling,
    NewListItem,
    OutsideQuote,
}

/// Insert into a new list or append an item to an existing list.
pub enum ListTarget {
    New(crate::ListKind),
    Existing(NodeId),
}

/// Apply a group of document changes atomically.
///
/// For example, a Markdown shortcut can delete a leading `# ` and turn the
/// paragraph into a heading in the same transaction (see [`Edit`]).
///
/// The selection is expressed in the original document and mapped on success.
///
/// ```
/// use stratalith_document::kind;
/// use stratalith_document::builder::{document, paragraph};
/// use stratalith_document::{
///     Affinity, BeforeEditPosition, TextBlockPosition, Edit, NodeKind, BlockSpan, Transaction,
/// };
///
/// let mut doc = document([paragraph([])])?;
/// let at = TextBlockPosition { block: doc.blocks()[0], offset: 0, affinity: Affinity::Downstream };
/// let before = BeforeEditPosition::from(at);
/// let tx = Transaction::new([Edit::InsertText { at, text: "c😀".into() }]);
/// let mut selection = BlockSpan::caret(at);
///
/// let changes = tx.apply(&mut doc, Some(&mut selection))?;
/// let mapped: TextBlockPosition = changes.get_position_after_edits(before)?.into();
///
/// let children = doc.node(at.block).unwrap().children();
/// assert_eq!(children.len(), 1);
/// assert_eq!(
///     doc.node(children[0]).unwrap().kind(),
///     &NodeKind::Text(kind::Text("c😀".into())),
/// );
/// assert_eq!(selection.focus().offset, 2);
/// assert_eq!(mapped.offset, 2);
/// # Ok::<(), Box<dyn std::error::Error>>(())
/// ```
pub struct Transaction {
    edits: Vec<Edit>,
}

impl Transaction {
    pub fn new(edits: impl IntoIterator<Item = Edit>) -> Self {
        Self {
            edits: edits.into_iter().collect(),
        }
    }

    /// Apply all edits atomically. A supplied selection is validated against the
    /// original document and updated only after all edits succeed.
    ///
    /// ```
    /// use stratalith_document::builder::{document, paragraph};
    /// use stratalith_document::{Affinity, TextBlockPosition, BlockSpan, Edit, Transaction};
    /// let mut doc = document([paragraph([])])?;
    /// let at = TextBlockPosition { block: doc.blocks()[0], offset: 0, affinity: Affinity::Downstream };
    /// let typing = Transaction::new([Edit::InsertText { at, text: "猫".into() }]);
    /// let mut selection = BlockSpan::caret(at);
    ///
    /// typing.apply(&mut doc, Some(&mut selection))?;
    ///
    /// assert_eq!(selection.focus().offset, 1);
    /// # Ok::<(), Box<dyn std::error::Error>>(())
    /// ```
    ///
    /// Pass `None` to edit the document without tracking a selection.
    ///
    /// ```
    /// use stratalith_document::{builder, Edit, Transaction};
    /// let mut doc = builder::document([builder::paragraph([builder::text("old")])])?;
    /// let node = doc.node(doc.blocks()[0]).unwrap().children()[0];
    ///
    /// Transaction::new([Edit::ReplaceNodeText { node, text: "new".into() }]).apply(&mut doc, None)?;
    ///
    /// assert_eq!(doc.text_content(doc.blocks()[0]).as_deref(), Some("new"));
    /// # Ok::<(), Box<dyn std::error::Error>>(())
    /// ```
    pub fn apply(
        mut self,
        document: &mut Document,
        selection: Option<&mut BlockSpan>,
    ) -> Result<ChangeSet, EditError> {
        if let Some(span) = selection.as_deref() {
            span.validate(document)?;
        } else if matches!(self.edits.as_slice(), [Edit::ReplaceNodeText { .. }]) {
            // Replacing a leaf validates the target before its single write.
            let mut changes = Vec::new();
            document.apply(self.edits.pop().unwrap(), &mut changes)?;
            return Ok(ChangeSet(changes));
        }
        let (staged, changes) = self.stage(document)?;
        if let Some(span) = selection {
            *span = changes.map_selection(*span)?;
        }
        *document = staged;
        Ok(changes)
    }

    /// Preview a command on an independent tree. Inspect the proposed document
    /// and its position changes before deciding whether to adopt it.
    ///
    /// ```
    /// use stratalith_document::{builder, Affinity, TextBlockPosition, Edit, Transaction};
    /// let doc = builder::document([builder::paragraph([builder::text("abc")])])?;
    /// let at = TextBlockPosition { block: doc.blocks()[0], offset: 1, affinity: Affinity::Downstream };
    /// let insert = Edit::InsertText { at, text: "!".into() };
    ///
    /// let (staged, _) = Transaction::new([insert]).stage(&doc)?;
    ///
    /// assert_eq!(staged.text_content(staged.blocks()[0]).as_deref(), Some("a!bc"));
    /// assert_eq!(doc.text_content(doc.blocks()[0]).as_deref(), Some("abc"));
    /// # Ok::<(), Box<dyn std::error::Error>>(())
    /// ```
    pub fn stage(self, document: &Document) -> Result<(Document, ChangeSet), EditError> {
        for edit in &self.edits {
            if let Edit::InsertNode { id, .. } = edit
                && document.previously_issued(*id)
                && document.node(*id).is_none()
            {
                return Err(crate::DocumentError::NodeUnavailable(*id).into());
            }
        }
        self.stage_checked(document)
    }

    fn stage_checked(self, document: &Document) -> Result<(Document, ChangeSet), EditError> {
        // Apply to an independent tree so a failed edit leaves the source intact.
        let mut staged = document.clone();
        let mut changes = Vec::new();
        let mut removed_blocks = std::collections::HashMap::new();
        for edit in self.edits {
            match &edit {
                Edit::RemoveNode(id) => staged.capture_text_before_subtree_removal(
                    *id,
                    changes.len(),
                    &mut removed_blocks,
                ),
                // A replacement may target another block or an intermediate
                // value of the moved block. Map the original to its final text.
                Edit::InsertNode { .. } | Edit::ReplaceNodeText { .. } => {}
                _ => staged.finalize_position_changes_for_removed_blocks(
                    &mut removed_blocks,
                    &mut changes,
                ),
            }
            staged.apply(edit, &mut changes)?;
        }
        staged.finalize_position_changes_for_removed_blocks(&mut removed_blocks, &mut changes);
        Ok((staged, ChangeSet(changes)))
    }
}

/// Ordered block-coordinate changes.
///
/// Offsets use the units defined by [`TextBlockPosition`]. An insertion's `len` is
/// the cursor-position-based length of the inserted text.
pub enum Change {
    Insert {
        block: NodeId,
        offset: usize,
        len: usize,
    },
    Delete {
        block: NodeId,
        start: usize,
        end: usize,
    },
    Split {
        left: NodeId,
        right: NodeId,
        offset: usize,
    },
    Join {
        left: NodeId,
        right: NodeId,
        offset: usize,
    },
    /// Where the original block's prefix, insertion point and suffix ended up.
    InsertFragment {
        at: TextBlockPosition,
        prefix: NodeId,
        caret: TextBlockPosition,
        suffix: TextBlockPosition,
    },
    RemoveBlock {
        block: NodeId,
        into: Option<TextBlockPosition>,
    },
}

/// A position in the document before applying a change set.
pub struct BeforeEditPosition(TextBlockPosition);

impl From<TextBlockPosition> for BeforeEditPosition {
    /// The position must be valid in the original document of the change set
    /// it will be passed to.
    fn from(position: TextBlockPosition) -> Self {
        Self(position)
    }
}

/// A position in the document after applying a change set.
pub struct AfterEditPosition(TextBlockPosition);

impl From<AfterEditPosition> for TextBlockPosition {
    fn from(position: AfterEditPosition) -> Self {
        position.0
    }
}

/// Carry selections or saved caret positions forward after a transaction.
/// Use [`Self::map_selection`] for another selection in the original document,
/// or [`Self::get_position_after_edits`] for a single saved position.
pub struct ChangeSet(Vec<Change>);

impl ChangeSet {
    pub fn changes(&self) -> &[Change] {
        &self.0
    }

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
    pub fn map_selection(&self, selection: BlockSpan) -> Result<BlockSpan, PositionError> {
        Ok(BlockSpan::new(
            self.map_position(selection.anchor())?,
            self.map_position(selection.focus())?,
        ))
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
    pub fn get_position_after_edits(
        &self,
        before: BeforeEditPosition,
    ) -> Result<AfterEditPosition, PositionError> {
        self.map_position(before.0).map(AfterEditPosition)
    }

    fn map_position(&self, pos: TextBlockPosition) -> Result<TextBlockPosition, PositionError> {
        self.0
            .iter()
            .try_fold(pos, |pos, change| change.map_position(pos))
    }
}

impl Change {
    fn map_position(&self, mut pos: TextBlockPosition) -> Result<TextBlockPosition, PositionError> {
        let follows = |offset| {
            pos.offset > offset
                || (pos.offset == offset && matches!(pos.affinity, Affinity::Downstream))
        };
        match *self {
            Change::Insert { block, offset, len } if pos.block == block && follows(offset) => {
                pos.offset += len
            }
            Change::Delete { block, start, end } if pos.block == block && pos.offset > start => {
                pos.offset -= pos.offset.min(end) - start
            }
            Change::Split {
                left,
                right,
                offset,
            } if pos.block == left && follows(offset) => {
                pos.block = right;
                pos.offset -= offset;
            }
            Change::Join {
                left,
                right,
                offset,
            } if pos.block == right => {
                pos.block = left;
                pos.offset += offset;
            }
            Change::InsertFragment {
                at,
                prefix,
                caret,
                suffix,
            } if pos.block == at.block => {
                if pos.offset > at.offset {
                    pos.block = suffix.block;
                    pos.offset = suffix.offset + (pos.offset - at.offset);
                } else if pos.offset == at.offset && matches!(pos.affinity, Affinity::Downstream) {
                    pos = caret;
                } else {
                    pos.block = prefix;
                }
            }
            Change::RemoveBlock { block, into } if pos.block == block => {
                let into = into.ok_or(PositionError::NoCursorPosition(block))?;
                pos.block = into.block;
                pos.offset = into.offset;
            }
            _ => {}
        }
        Ok(pos)
    }
}

#[derive(Debug)]
pub enum EditError {
    Document(crate::DocumentError),
    Position(PositionError),
    ExpectedParagraph(NodeId),
    NotAdjacentParagraphs,
    CannotMoveListItem(NodeId),
    IncompatibleBlockContents,
}

impl From<crate::DocumentError> for EditError {
    fn from(error: crate::DocumentError) -> Self {
        Self::Document(error)
    }
}

impl From<PositionError> for EditError {
    fn from(error: PositionError) -> Self {
        Self::Position(error)
    }
}

impl std::fmt::Display for EditError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Document(e) => e.fmt(f),
            Self::Position(e) => e.fmt(f),
            Self::ExpectedParagraph(id) => write!(f, "expected paragraph at {id:?}"),
            Self::CannotMoveListItem(id) => write!(f, "list item {id:?} cannot move to that level"),
            Self::NotAdjacentParagraphs => {
                f.write_str("paragraphs must be consecutive siblings in document order")
            }
            Self::IncompatibleBlockContents => {
                f.write_str("cannot join code block content with inline content")
            }
        }
    }
}
impl std::error::Error for EditError {}

#[cfg(test)]
mod tests {
    use super::{BeforeEditPosition, Edit, EditError, Transaction};
    use crate::builder::{NodeBuilder, block, document, emphasis, inline, paragraph, strong, text};
    use crate::kind;
    use crate::{
        Affinity, BlockKind, BlockSpan, Document, NodeId, NodeKind, PositionError,
        TextBlockPosition,
    };

    fn pos(block: NodeId, offset: usize) -> TextBlockPosition {
        TextBlockPosition {
            block,
            offset,
            affinity: Affinity::Downstream,
        }
    }

    fn caret(at: TextBlockPosition) -> BlockSpan {
        BlockSpan::caret(at)
    }

    #[test]
    fn retired_ids_cannot_be_reassigned_in_a_later_transaction() {
        let mut doc = document([paragraph([text("old")]), paragraph([])]).unwrap();
        let (block, other) = (doc.blocks()[0], doc.blocks()[1]);
        let leaf = doc.node(block).unwrap().children()[0];
        Transaction::new([Edit::RemoveNode(block)])
            .apply(&mut doc, None)
            .unwrap();
        let next = doc.unissued_node_ids().next();
        for (id, parent, kind) in [
            (block, None, NodeKind::from(kind::Paragraph)),
            (leaf, Some(other), NodeKind::from(kind::Text("new".into()))),
        ] {
            let tx = || {
                Transaction::new([Edit::InsertNode {
                    id,
                    parent,
                    index: 0,
                    kind: kind.clone(),
                }])
            };
            let expected = crate::DocumentError::NodeUnavailable(id);
            assert!(matches!(tx().stage(&doc), Err(EditError::Document(e)) if e == expected));
            assert!(
                matches!(tx().apply(&mut doc, None), Err(EditError::Document(e)) if e == expected)
            );
            assert!(doc.node(id).is_none());
            assert_eq!(doc.unissued_node_ids().next(), next);
        }
    }

    #[test]
    fn moved_block_keeps_selection_across_an_unrelated_replacement() {
        let mut doc = document([paragraph([text("猫🌱")]), paragraph([text("xy")])]).unwrap();
        let (block, other) = (doc.blocks()[0], doc.blocks()[1]);
        let leaf = doc.node(block).unwrap().children()[0];
        let other_leaf = doc.node(other).unwrap().children()[0];
        let original = BlockSpan::new(pos(block, 2), pos(block, 1));
        let mut selection = original;
        let changes = Transaction::new([
            Edit::RemoveNode(block),
            Edit::ReplaceNodeText {
                node: other_leaf,
                text: "x🪴y".into(),
            },
            Edit::InsertNode {
                id: block,
                parent: None,
                index: 1,
                kind: kind::Paragraph.into(),
            },
            Edit::InsertNode {
                id: leaf,
                parent: Some(block),
                index: 0,
                kind: kind::Text("猫🌱".into()).into(),
            },
        ])
        .apply(&mut doc, Some(&mut selection))
        .unwrap();
        assert_eq!(doc.blocks(), &[other, block]);
        assert_eq!(selection, original);
        assert_eq!(
            changes.map_selection(caret(pos(other, 1))).unwrap(),
            caret(pos(other, 2))
        );
    }

    #[test]
    fn restored_block_maps_both_affinities_from_original_to_final_text() {
        let mut doc = document([paragraph([text("猫🌱")])]).unwrap();
        let block = doc.blocks()[0];
        let leaf = doc.node(block).unwrap().children()[0];
        let up = TextBlockPosition {
            affinity: Affinity::Upstream,
            ..pos(block, 1)
        };
        let mut selection = BlockSpan::new(pos(block, 1), up);
        let changes = Transaction::new([
            Edit::RemoveNode(block),
            Edit::InsertNode {
                id: block,
                parent: None,
                index: 0,
                kind: kind::Paragraph.into(),
            },
            Edit::InsertNode {
                id: leaf,
                parent: Some(block),
                index: 0,
                kind: kind::Text("仮".into()).into(),
            },
            Edit::ReplaceNodeText {
                node: leaf,
                text: "猫e\u{301}🌱".into(),
            },
        ])
        .apply(&mut doc, Some(&mut selection))
        .unwrap();
        assert_eq!(selection, BlockSpan::new(pos(block, 3), up));
        assert!(matches!(changes.changes(),
            [crate::Change::Insert { block: id, offset: 1, len: 2 }] if *id == block));
    }

    #[test]
    fn moving_a_subtree_in_one_edit_sequence_preserves_ids_and_selection() {
        let mut doc = document([paragraph([text("cat")]), paragraph([])]).unwrap();
        let (block, other) = (doc.blocks()[0], doc.blocks()[1]);
        let leaf = doc.node(block).unwrap().children()[0];
        let before = BlockSpan::new(pos(block, 3), pos(block, 1));
        let mut selection = before;
        let move_block = Transaction::new([
            Edit::RemoveNode(block),
            Edit::InsertNode {
                id: block,
                parent: None,
                index: 1,
                kind: kind::Paragraph.into(),
            },
            Edit::InsertNode {
                id: leaf,
                parent: Some(block),
                index: 0,
                kind: kind::Text("cat".into()).into(),
            },
        ]);

        move_block.apply(&mut doc, Some(&mut selection)).unwrap();

        assert_eq!(doc.blocks(), &[other, block]);
        assert_eq!(doc.node(block).unwrap().children(), &[leaf]);
        assert_eq!(selection, before);
    }

    #[test]
    fn rejected_node_insertion_preserves_the_root_and_next_id() {
        let mut doc = document([paragraph([])]).unwrap();
        let original = doc.blocks()[0];
        let id = doc.unissued_node_ids().next().unwrap();
        let change = Transaction::new([
            Edit::RemoveNode(original),
            Edit::InsertNode {
                id,
                parent: None,
                index: 0,
                kind: kind::Paragraph.into(),
            },
            Edit::InsertNode {
                id,
                parent: None,
                index: 1,
                kind: kind::Paragraph.into(),
            },
        ]);

        let result = change.apply(&mut doc, None);

        assert!(
            matches!(result, Err(EditError::Document(crate::DocumentError::NodeUnavailable(used))) if used == id)
        );
        assert_eq!(doc.blocks(), &[original]);
        assert_eq!(doc.unissued_node_ids().next(), Some(id));
    }

    #[test]
    fn removing_the_last_text_block_without_a_selection_leaves_an_empty_document() {
        let mut doc = document([paragraph([])]).unwrap();
        let block = doc.blocks()[0];
        let saved = caret(pos(block, 0));

        let changes = Transaction::new([Edit::RemoveNode(block)])
            .apply(&mut doc, None)
            .unwrap();
        let mapped = changes.map_selection(saved);

        assert!(doc.blocks().is_empty());
        assert!(matches!(mapped, Err(PositionError::NoCursorPosition(id)) if id == block));
    }

    #[test]
    fn removing_the_last_caret_destination_rolls_back_a_tracked_edit() {
        let mut doc = document([paragraph([])]).unwrap();
        let block = doc.blocks()[0];
        let mut selection = caret(pos(block, 0));

        let result =
            Transaction::new([Edit::RemoveNode(block)]).apply(&mut doc, Some(&mut selection));

        assert!(
            matches!(result, Err(EditError::Position(PositionError::NoCursorPosition(id))) if id == block)
        );
        assert_eq!(doc.blocks(), &[block]);
        assert_eq!(selection, caret(pos(block, 0)));
    }

    #[test]
    fn distinct_inline_insertions_map_the_caret_between_them() {
        let mut doc = document([paragraph([text("aa")])]).unwrap();
        let block = doc.blocks()[0];
        let mut ids = doc.unissued_node_ids();
        let insert = |id, index| Edit::InsertNode {
            id,
            parent: Some(block),
            index,
            kind: kind::Text("a".into()).into(),
        };
        let edit = Transaction::new([
            insert(ids.next().unwrap(), 0),
            insert(ids.next().unwrap(), 2),
        ]);
        let mut selection = caret(pos(block, 1));

        edit.apply(&mut doc, Some(&mut selection)).unwrap();

        assert_eq!(selection.focus(), pos(block, 2));
    }

    fn greeting<'a>(
        hello: &'a mut Option<NodeId>,
        world: &'a mut Option<NodeId>,
    ) -> NodeBuilder<'a, BlockKind> {
        paragraph([strong([
            text("Hello ").capture(hello),
            emphasis([text("go😀").capture(world)]),
        ])])
    }

    fn nested() -> (Document, NodeId, NodeId, NodeId) {
        let (mut hello, mut world) = (None, None);
        let doc = document([greeting(&mut hello, &mut world)]).unwrap();
        let block = doc.blocks()[0];
        (doc, block, hello.unwrap(), world.unwrap())
    }

    fn assert_text(doc: &Document, id: NodeId, expected: &str) {
        assert_eq!(
            doc.node(id).unwrap().kind(),
            &NodeKind::Text(kind::Text(expected.into()))
        );
    }

    #[test]
    fn insertion_uses_affinity_at_nested_boundary() {
        for (affinity, hello_after, world_after) in [
            (Affinity::Upstream, "Hello !", "go😀"),
            (Affinity::Downstream, "Hello ", "!go😀"),
        ] {
            let (mut doc, block, hello, world) = nested();
            let at = TextBlockPosition {
                affinity,
                ..pos(block, 6)
            };
            let tx = Transaction::new([Edit::InsertText {
                at,
                text: "!".into(),
            }]);

            let mut selection = caret(pos(block, 6));

            tx.apply(&mut doc, Some(&mut selection)).unwrap();

            assert_text(&doc, hello, hello_after);
            assert_text(&doc, world, world_after);
            assert_eq!(selection.focus(), pos(block, 7));
        }
    }

    #[test]
    fn reversed_deletion_retains_both_partial_text_nodes() {
        let (mut doc, block, hello, world) = nested();
        let mut after = BlockSpan::new(pos(block, 8), pos(block, 4));
        let tx = Transaction::new([Edit::Delete(after)]);

        tx.apply(&mut doc, Some(&mut after)).unwrap();

        assert_text(&doc, hello, "Hell");
        assert_text(&doc, world, "😀");
        assert_eq!(
            (after.anchor(), after.focus()),
            (pos(block, 4), pos(block, 4))
        );
    }

    #[test]
    fn split_inside_nested_text_recreates_the_open_ancestors_and_maps_both_sides() {
        let (mut doc, block, hello, world) = nested();
        let at = pos(block, 7);
        let upstream = TextBlockPosition {
            affinity: Affinity::Upstream,
            ..at
        };
        let tx = Transaction::new([Edit::SplitParagraph(at)]);
        let before = BeforeEditPosition::from(pos(block, 9));

        let mut after = BlockSpan::new(upstream, at);

        let changes = tx.apply(&mut doc, Some(&mut after)).unwrap();
        let mapped: TextBlockPosition = changes.get_position_after_edits(before).unwrap().into();

        let right = doc.blocks()[1];
        let bold = doc.node(right).unwrap().children()[0];
        let emphasis = doc.node(bold).unwrap().children()[0];
        let suffix = doc.node(emphasis).unwrap().children()[0];
        assert_eq!(
            doc.node(bold).unwrap().kind(),
            &NodeKind::Strong(kind::Strong)
        );
        assert_eq!(
            doc.node(emphasis).unwrap().kind(),
            &NodeKind::Emphasis(kind::Emphasis)
        );
        assert_eq!(doc.node(suffix).unwrap().parent(), Some(emphasis));
        assert_text(&doc, hello, "Hello ");
        assert_text(&doc, world, "g");
        assert_text(&doc, suffix, "o😀");
        assert_eq!((after.anchor(), after.focus()), (upstream, pos(right, 0)));
        assert_eq!(mapped, pos(right, 2));
    }

    #[test]
    fn joining_nested_sibling_paragraphs_merges_text_and_maps_a_later_insertion() {
        let (mut left, mut right, mut first, mut second) = (None, None, None, None);
        let mut doc = document([block(
            kind::BlockQuote,
            [
                paragraph([text("c").capture(&mut first)]).capture(&mut left),
                paragraph([text("a").capture(&mut second)]).capture(&mut right),
            ],
        )])
        .unwrap();
        let quote = doc.blocks()[0];
        let (left, right) = (left.unwrap(), right.unwrap());
        let tx = Transaction::new([
            Edit::JoinParagraphs { left, right },
            Edit::InsertText {
                at: pos(left, 2),
                text: "t".into(),
            },
        ]);

        let mut after = caret(pos(right, 1));

        tx.apply(&mut doc, Some(&mut after)).unwrap();

        assert_text(&doc, first.unwrap(), "cat");
        assert!(doc.node(second.unwrap()).is_none());
        assert_eq!(doc.node(quote).unwrap().children(), &[left]);
        assert_eq!(after.focus(), pos(left, 3));
    }

    #[test]
    fn deleting_across_blocks_removes_intervening_content_and_moves_intact_suffix() {
        let (mut hello, mut world, mut middle, mut last, mut suffix) =
            (None, None, None, None, None);
        let mut doc = document([
            greeting(&mut hello, &mut world),
            block(
                kind::BlockQuote,
                [
                    paragraph([]).capture(&mut middle),
                    paragraph([
                        inline(kind::HardBreak, []),
                        inline(kind::Code("x".into()), []).capture(&mut suffix),
                    ])
                    .capture(&mut last),
                ],
            ),
        ])
        .unwrap();
        let (first, quote) = (doc.blocks()[0], doc.blocks()[1]);
        let (middle, last) = (middle.unwrap(), last.unwrap());
        let tx = Transaction::new([Edit::Delete(BlockSpan::new(pos(last, 1), pos(first, 5)))]);
        let before = BeforeEditPosition::from(pos(last, 0));

        let mut after = BlockSpan::new(pos(last, 2), pos(middle, 0));

        let changes = tx.apply(&mut doc, Some(&mut after)).unwrap();
        let mapped: TextBlockPosition = changes.get_position_after_edits(before).unwrap().into();

        assert_eq!(after.anchor(), pos(first, 6));
        assert_eq!(after.focus(), pos(first, 5));
        assert_eq!(mapped, pos(first, 5));
        assert_text(&doc, hello.unwrap(), "Hello");
        assert_eq!(doc.node(suffix.unwrap()).unwrap().parent(), Some(first));
        for removed in [world.unwrap(), quote, middle, last] {
            assert!(doc.node(removed).is_none());
        }
    }

    #[test]
    fn failure_after_split_preserves_document_and_id_allocation() {
        let (mut doc, block, _, world) = nested();
        let (mut control, _, _, _) = nested();
        let tx = Transaction::new([
            Edit::SplitParagraph(pos(block, 7)),
            Edit::SplitParagraph(pos(block, 8)),
        ]);

        let before = caret(pos(block, 8));
        let mut selection = before;

        let result = tx.apply(&mut doc, Some(&mut selection));

        assert!(matches!(
            result,
            Err(EditError::Position(PositionError::OffsetOutOfBounds { .. }))
        ));
        assert_eq!(selection, before);
        assert_eq!(doc.blocks(), &[block]);
        assert_text(&doc, world, "go😀");
        assert_eq!(
            doc.insert_top_level_block(1, kind::Paragraph),
            control.insert_top_level_block(1, kind::Paragraph)
        );
    }

    #[test]
    fn deleting_image_keeps_the_left_id_when_neighboring_text_merges() {
        let (mut left, mut image, mut description, mut right) = (None, None, None, None);
        let mut doc = document([paragraph([
            text("a").capture(&mut left),
            inline(
                kind::Image {
                    url: "a.png".into(),
                    title: None,
                },
                [text("Description").capture(&mut description)],
            )
            .capture(&mut image),
            text("b").capture(&mut right),
        ])])
        .unwrap();
        let block = doc.blocks()[0];
        let tx = Transaction::new([Edit::Delete(BlockSpan::new(pos(block, 1), pos(block, 2)))]);

        let mut after = caret(pos(block, 3));

        tx.apply(&mut doc, Some(&mut after)).unwrap();

        assert_text(&doc, left.unwrap(), "ab");
        assert_eq!(after.focus(), pos(block, 2));
        for removed in [image.unwrap(), description.unwrap(), right.unwrap()] {
            assert!(doc.node(removed).is_none());
        }
    }

    #[test]
    fn split_at_start_moves_the_whole_subtree_with_its_ids() {
        let (mut doc, block, hello, world) = nested();
        let bold = doc.node(hello).unwrap().parent().unwrap();
        let tx = Transaction::new([Edit::SplitParagraph(pos(block, 0))]);

        let mut after = caret(pos(block, 0));

        tx.apply(&mut doc, Some(&mut after)).unwrap();

        assert!(doc.node(block).unwrap().children().is_empty());
        assert_eq!(doc.node(after.focus().block).unwrap().children(), &[bold]);
        assert_eq!(doc.node(bold).unwrap().parent(), Some(after.focus().block));
        assert_text(&doc, world, "go😀");
    }
}
