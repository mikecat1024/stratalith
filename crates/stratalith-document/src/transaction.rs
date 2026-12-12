use crate::{Change, BlockSpan, Document, NodeId, PositionError, TextBlockPosition};

pub use crate::command::{Edit, ListTarget, SplitPlacement};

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
        self,
        document: &mut Document,
        selection: Option<&mut BlockSpan>,
    ) -> Result<ChangeSet, EditError> {
        document.apply_edits::<crate::document::DocumentEdits>(self.edits, selection).map(ChangeSet)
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
        // Apply to an independent tree so a failed edit leaves the source intact.
        let (document, changes) =
            document.stage_edits::<crate::document::DocumentEdits>(self.edits)?;
        Ok((document, ChangeSet(changes)))
    }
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
        crate::commit::map_selection(&self.0, selection).map_err(PositionError::NoCursorPosition)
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
        crate::remap::apply(&self.0, pos).map_err(PositionError::NoCursorPosition)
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

    #[test]
    fn code_insertions_preserve_language_and_map_both_affinities() {
        for code in ["", "a猫😀e\u{301}"] {
            let original = document([
                block(kind::CodeBlock { language: Some("rust".into()), code: code.into() }, []),
                paragraph([text("other")]),
            ]).unwrap();
            let id = original.blocks()[0];
            let other = pos(original.blocks()[1], 3);
            let len = code.chars().count();
            for offset in 0..=len + 1 {
                let at = pos(id, offset);
                let up = TextBlockPosition { affinity: Affinity::Upstream, ..at };
                for input in ["", "界😀", "\n"] {
                    let edit = if input == "\n" {
                        Edit::InsertHardBreak(at)
                    } else {
                        Edit::InsertText { at, text: input.into() }
                    };
                    let mut doc = original.clone();
                    let mut selection = BlockSpan::new(up, at);
                    let result = Transaction::new([edit]).apply(&mut doc, Some(&mut selection));
                    if offset > len {
                        assert!(matches!(
                            result,
                            Err(EditError::Position(PositionError::OffsetOutOfBounds {
                                offset: actual, len: size
                            })) if actual == offset && size == len
                        ));
                        assert_eq!(doc, original);
                        assert_eq!(selection, BlockSpan::new(up, at));
                        continue;
                    }
                    let changes = result.unwrap();
                    let mut expected = code.to_owned();
                    let byte = code.char_indices().nth(offset).map_or(code.len(), |(i, _)| i);
                    expected.insert_str(byte, input);
                    let NodeKind::CodeBlock(data) = doc.node(id).unwrap().kind() else { panic!() };
                    assert_eq!(data.code, expected);
                    assert_eq!(data.language.as_deref(), Some("rust"));
                    assert_eq!(selection.anchor(), up);
                    assert_eq!(selection.focus(), pos(id, offset + input.chars().count()));
                    assert_eq!(changes.map_position(other).unwrap(), other);
                }
            }
        }
    }

    #[test]
    fn code_typing_uses_the_staged_offset_and_rolls_back_a_late_error() {
        let original = document([
            block(kind::CodeBlock { language: None, code: "a".into() }, []),
            paragraph([text("b")]),
        ]).unwrap();
        let id = original.blocks()[0];
        let second = original.blocks()[1];
        let before = caret(pos(id, 1));
        let ids: Vec<_> = original.unissued_node_ids().take(4).collect();
        for end in [3, 4] {
            let mut doc = original.clone();
            let mut selection = before;
            let result = Transaction::new([
                Edit::InsertText { at: pos(id, 1), text: "😀".into() },
                Edit::WrapInQuote(second),
                Edit::InsertHardBreak(pos(id, 2)),
                Edit::WrapInList {
                    block: second,
                    list: crate::ListTarget::New(kind::ListKind::Bullet),
                },
                Edit::InsertText { at: pos(id, end), text: "猫".into() },
            ]).apply(&mut doc, Some(&mut selection));
            if end == 3 {
                let changes = result.unwrap();
                assert_eq!(doc.unissued_node_ids().next(), Some(ids[3]));
                assert_eq!(doc.blocks()[1], ids[0]);
                assert_eq!(doc.node(ids[0]).unwrap().children(), &[ids[1]]);
                assert_eq!(doc.node(ids[1]).unwrap().children(), &[ids[2]]);
                assert_eq!(doc.node(ids[2]).unwrap().children(), &[second]);
                assert_eq!(doc.node(ids[0]).unwrap().parent(), None);
                assert_eq!(doc.node(ids[1]).unwrap().parent(), Some(ids[0]));
                assert_eq!(doc.node(ids[2]).unwrap().parent(), Some(ids[1]));
                assert_eq!(doc.node(second).unwrap().parent(), Some(ids[2]));
                assert!(doc.node(ids[1]).unwrap().is_kind(kind::List {
                    kind: kind::ListKind::Bullet, tight: true,
                }));
                assert!(doc.node(ids[2]).unwrap().is_kind(kind::ListItem));
                assert!(doc.node(ids[3]).is_none());
                assert_eq!(doc.text_content(id).as_deref(), Some("a😀\n猫"));
                assert_eq!(selection, caret(pos(id, 4)));
                assert_eq!(changes.map_selection(before).unwrap(), selection);
                assert!(doc.node(doc.blocks()[1]).unwrap().is_kind(kind::BlockQuote));
            } else {
                assert!(matches!(result, Err(EditError::Position(
                    PositionError::OffsetOutOfBounds { offset: 4, len: 3 }
                ))));
                assert_eq!(doc, original);
                assert_eq!(selection, before);
                assert_eq!(doc.unissued_node_ids().next(), Some(ids[0]));
                assert!(ids.iter().all(|id| doc.node(*id).is_none()));
                Transaction::new([Edit::WrapInQuote(second)])
                    .apply(&mut doc, Some(&mut selection)).unwrap();
                assert_eq!(doc.blocks()[1], ids[0]);
                assert_eq!(doc.unissued_node_ids().next(), Some(ids[1]));
                assert!(ids[1..].iter().all(|id| doc.node(*id).is_none()));
            }
        }
    }

    #[test]
    fn staged_code_widths_count_scalars_separately_for_each_block() {
        let code = || block(kind::CodeBlock { language: None, code: String::new() }, []);
        let original = document([code(), code()]).unwrap();
        let a = original.blocks()[0];
        let b = original.blocks()[1];
        for offset in 0..=3 {
            let mut doc = original.clone();
            let result = Transaction::new([
                Edit::InsertText { at: pos(a, 0), text: "😀猫".into() },
                Edit::InsertHardBreak(pos(b, 0)),
                Edit::InsertText { at: pos(b, offset), text: "x".into() },
            ]).apply(&mut doc, None);
            if offset <= 1 {
                result.unwrap();
                assert_eq!(doc.text_content(a).as_deref(), Some("😀猫"));
                let expected = if offset == 0 { "x\n" } else { "\nx" };
                assert_eq!(doc.text_content(b).as_deref(), Some(expected));
            } else {
                assert!(matches!(result, Err(EditError::Position(
                    PositionError::OffsetOutOfBounds { len: 1, .. }
                ))));
                assert_eq!(doc, original);
            }
        }
    }

    #[test]
    fn code_replacement_resets_only_the_target_width_in_a_batch() {
        let code = || block(kind::CodeBlock { language: None, code: "abc".into() }, []);
        let original = document([code(), code()]).unwrap();
        let a = original.blocks()[0];
        let b = original.blocks()[1];
        for offset in [1, 2] {
            let mut doc = original.clone();
            let before = caret(pos(b, 3));
            let mut selection = before;
            let result = Transaction::new([
                Edit::InsertHardBreak(pos(a, 3)),
                Edit::ReplaceNodeText { node: a, text: "😀".into() },
                Edit::InsertHardBreak(pos(b, 3)),
                Edit::InsertText { at: pos(a, offset), text: "猫".into() },
            ]).apply(&mut doc, Some(&mut selection));
            if offset == 1 {
                let changes = result.unwrap();
                assert_eq!(doc.text_content(a).as_deref(), Some("😀猫"));
                assert_eq!(doc.text_content(b).as_deref(), Some("abc\n"));
                assert_eq!(selection, caret(pos(b, 4)));
                assert_eq!(changes.map_selection(before).unwrap(), selection);
            } else {
                assert!(matches!(result, Err(EditError::Position(
                    PositionError::OffsetOutOfBounds { offset: 2, len: 1 }
                ))));
                assert_eq!(doc, original);
                assert_eq!(selection, before);
            }
        }
    }

    #[test]
    fn later_code_input_uses_only_committed_widths() {
        let mut doc = document([
            block(kind::CodeBlock { language: None, code: "a".into() }, []),
        ]).unwrap();
        let id = doc.blocks()[0];
        let mut selection = caret(pos(id, 1));
        Transaction::new([Edit::InsertText { at: pos(id, 1), text: "😀".into() }])
            .apply(&mut doc, Some(&mut selection)).unwrap();
        let committed = doc.clone();
        let rejected = Transaction::new([
            Edit::ReplaceNodeText { node: id, text: "longer".into() },
            Edit::InsertHardBreak(pos(id, 7)),
        ]);
        assert!(rejected.apply(&mut doc, Some(&mut selection)).is_err());
        assert_eq!(doc, committed);
        assert_eq!(selection, caret(pos(id, 2)));
        assert!(matches!(
            Transaction::new([Edit::InsertHardBreak(pos(id, 3))])
                .apply(&mut doc, Some(&mut selection)),
            Err(EditError::Position(PositionError::OffsetOutOfBounds { offset: 3, len: 2 }))
        ));
        Transaction::new([Edit::InsertHardBreak(pos(id, 2))])
            .apply(&mut doc, Some(&mut selection)).unwrap();
        assert_eq!(doc.text_content(id).as_deref(), Some("a😀\n"));
        assert_eq!(selection, caret(pos(id, 3)));

        Transaction::new([Edit::ReplaceNodeText { node: id, text: "猫".into() }])
            .apply(&mut doc, Some(&mut selection)).unwrap();
        assert_eq!(selection, caret(pos(id, 1)));
        Transaction::new([Edit::InsertHardBreak(pos(id, 1))])
            .apply(&mut doc, Some(&mut selection)).unwrap();
        assert_eq!(doc.text_content(id).as_deref(), Some("猫\n"));
        assert_eq!(selection, caret(pos(id, 2)));
    }

    #[test]
    fn single_text_paragraph_insertion_keeps_the_leaf_and_maps_every_cursor() {
        let mut leaf = None;
        let source = "a猫😀e\u{301}";
        let original = document([paragraph([text(source).capture(&mut leaf)])]).unwrap();
        let id = original.blocks()[0];
        let len = source.chars().count();
        for offset in 0..=len {
            for affinity in [Affinity::Upstream, Affinity::Downstream] {
                let mut doc = original.clone();
                let at = TextBlockPosition { affinity, ..pos(id, offset) };
                let changes = Transaction::new([Edit::InsertText { at, text: "界😀".into() }])
                    .apply(&mut doc, None).unwrap();
                let mut expected = source.to_owned();
                let byte = source.char_indices().nth(offset).map_or(source.len(), |(i, _)| i);
                expected.insert_str(byte, "界😀");
                let NodeKind::Text(t) = doc.node(leaf.unwrap()).unwrap().kind() else { panic!() };
                assert_eq!(t.0, expected);
                for i in 0..=len {
                    for side in [Affinity::Upstream, Affinity::Downstream] {
                        let p = TextBlockPosition { affinity: side, ..pos(id, i) };
                        let follows = i > offset || (i == offset && side == Affinity::Downstream);
                        let next = if follows { i + 2 } else { i };
                        assert_eq!(changes.map_position(p).unwrap(), TextBlockPosition { offset: next, ..p });
                    }
                }
            }
        }
    }

    #[test]
    fn heading_typing_preserves_level_and_leaf_across_a_quote_wrap() {
        use kind::HeadingLevel::{H1, H2, H3, H4, H5, H6};

        for level in [H1, H2, H3, H4, H5, H6] {
            let mut leaf = None;
            let mut doc = document([crate::builder::text_block(
                kind::Heading { level },
                [text("a😀").capture(&mut leaf)],
            )]).unwrap();
            let id = doc.blocks()[0];
            let before = caret(pos(id, 1));
            let mut selection = before;
            let changes = Transaction::new([
                Edit::InsertText { at: pos(id, 1), text: "猫".into() },
                Edit::WrapInQuote(id),
                Edit::InsertText { at: pos(id, 2), text: "b".into() },
            ]).apply(&mut doc, Some(&mut selection)).unwrap();
            assert!(doc.node(id).unwrap().is_kind(kind::Heading { level }));
            let NodeKind::Text(t) = doc.node(leaf.unwrap()).unwrap().kind() else { panic!() };
            assert_eq!(t.0, "a猫b😀");
            assert_eq!(selection, caret(pos(id, 3)));
            assert_eq!(changes.map_selection(before).unwrap(), selection);
        }
    }

    #[test]
    fn single_inline_code_uses_affinity_at_the_trailing_boundary() {
        let mut leaf = None;
        let original = document([paragraph([
            inline(kind::Code("a😀".into()), []).capture(&mut leaf),
        ])]).unwrap();
        let block = original.blocks()[0];
        for (offset, expected) in [(0, "猫a😀"), (1, "a猫😀"), (2, "a😀猫")] {
            for affinity in [Affinity::Upstream, Affinity::Downstream] {
                let at = TextBlockPosition { affinity, ..pos(block, offset) };
                let mut selection = caret(at);
                let mut doc = original.clone();
                let changes = Transaction::new([Edit::InsertText { at, text: "猫".into() }])
                    .apply(&mut doc, Some(&mut selection)).unwrap();
                let outside = offset == 2 && affinity == Affinity::Downstream;
                let code = if outside { "a😀" } else { expected };
                assert!(doc.node(leaf.unwrap()).unwrap().is_kind(kind::Code(code.into())));
                assert_eq!(doc.text_content(block).as_deref(), Some(expected));
                let children = doc.node(block).unwrap().children();
                assert_eq!(children.len(), if outside { 2 } else { 1 });
                if outside {
                    assert!(doc.node(children[1]).unwrap().is_kind(kind::Text("猫".into())));
                }
                assert_eq!(selection, changes.map_selection(caret(at)).unwrap());
                let shift = usize::from(affinity == Affinity::Downstream);
                assert_eq!(selection, caret(TextBlockPosition { offset: offset + shift, ..at }));
            }
        }
    }

    #[test]
    fn alternating_plain_blocks_use_their_own_staged_text() {
        let mut first = None;
        let mut second = None;
        let original = document([
            paragraph([text("😀").capture(&mut first)]),
            crate::builder::text_block(
                kind::Heading { level: kind::HeadingLevel::H2 },
                [text("xy").capture(&mut second)],
            ),
        ]).unwrap();
        let a = original.blocks()[0];
        let b = original.blocks()[1];
        for end in [2, 3] {
            let mut doc = original.clone();
            let before = BlockSpan::new(pos(a, 1), pos(b, 2));
            let mut selection = before;
            let result = Transaction::new([
                Edit::InsertText { at: pos(a, 0), text: "猫".into() },
                Edit::InsertText { at: pos(b, 1), text: "界".into() },
                Edit::InsertText { at: pos(a, end), text: "!".into() },
                Edit::InsertText { at: pos(b, 3), text: String::new() },
            ]).apply(&mut doc, Some(&mut selection));
            if end == 2 {
                let changes = result.unwrap();
                assert!(doc.node(first.unwrap()).unwrap().is_kind(kind::Text("猫😀!".into())));
                assert!(doc.node(second.unwrap()).unwrap().is_kind(kind::Text("x界y".into())));
                assert_eq!(selection, BlockSpan::new(pos(a, 3), pos(b, 3)));
                assert_eq!(changes.map_selection(before).unwrap(), selection);
            } else {
                assert!(matches!(result, Err(EditError::Position(
                    PositionError::OffsetOutOfBounds { offset: 3, len: 2 }
                ))));
                assert_eq!(doc, original);
                assert_eq!(selection, before);
            }
        }
    }

    #[test]
    fn rejected_plain_batch_does_not_shift_the_next_insertion() {
        let mut doc = document([paragraph([text("a")]), paragraph([text("b")])]).unwrap();
        let a = doc.blocks()[0];
        let b = doc.blocks()[1];
        let mut selection = BlockSpan::new(pos(a, 1), pos(b, 1));
        let insert = |id, offset, value: &str| Edit::InsertText {
            at: pos(id, offset),
            text: value.into(),
        };
        Transaction::new([insert(a, 1, "😀")])
            .apply(&mut doc, Some(&mut selection)).unwrap();
        let committed = doc.clone();
        let before = selection;
        let rejected = Transaction::new([insert(a, 0, "x"), insert(b, 2, "")]);
        assert!(matches!(
            rejected.apply(&mut doc, Some(&mut selection)),
            Err(EditError::Position(PositionError::OffsetOutOfBounds { offset: 2, len: 1 }))
        ));
        assert_eq!(doc, committed);
        assert_eq!(selection, before);
        Transaction::new([insert(b, 0, "猫"), insert(a, 2, "!")])
            .apply(&mut doc, Some(&mut selection)).unwrap();
        assert_eq!(doc.text_content(a).as_deref(), Some("a😀!"));
        assert_eq!(doc.text_content(b).as_deref(), Some("猫b"));
        assert_eq!(selection, BlockSpan::new(pos(a, 3), pos(b, 2)));
    }

    #[test]
    fn mixed_typing_retains_code_language_and_discards_a_rejected_newline() {
        let mut doc = document([
            paragraph([text("a")]),
            block(kind::CodeBlock { language: Some("rs".into()), code: "😀".into() }, []),
        ]).unwrap();
        let p = doc.blocks()[0];
        let c = doc.blocks()[1];
        let mut selection = BlockSpan::new(pos(p, 1), pos(c, 1));
        let changes = Transaction::new([
            Edit::InsertText { at: pos(p, 0), text: "猫".into() },
            Edit::InsertText { at: pos(c, 1), text: String::new() },
            Edit::InsertHardBreak(pos(c, 1)),
        ]).apply(&mut doc, Some(&mut selection)).unwrap();
        assert!(matches!(
            changes.0.as_slice(),
            [
                crate::Change::Insert { block: first, offset: 0, len: 1 },
                crate::Change::Insert { block: second, offset: 1, len: 1 },
            ] if *first == p && *second == c
        ));
        let before = doc.clone();
        let rejected = Transaction::new([
            Edit::InsertHardBreak(pos(c, 0)),
            Edit::InsertText { at: pos(p, 3), text: "!".into() },
        ]);
        assert!(rejected.apply(&mut doc, Some(&mut selection)).is_err());
        assert_eq!(doc, before);
        assert_eq!(selection, BlockSpan::new(pos(p, 2), pos(c, 2)));
        Transaction::new([
            Edit::InsertText { at: pos(c, 2), text: "界".into() },
            Edit::InsertText { at: pos(p, 1), text: "x".into() },
        ]).apply(&mut doc, Some(&mut selection)).unwrap();
        assert!(doc.node(c).unwrap().is_kind(kind::CodeBlock {
            language: Some("rs".into()),
            code: "😀\n界".into(),
        }));
        assert_eq!(doc.text_content(p).as_deref(), Some("猫xa"));
        assert_eq!(selection, BlockSpan::new(pos(p, 3), pos(c, 3)));
    }

    #[test]
    fn inline_code_boundary_moves_only_after_committed_input() {
        let mut leaf = None;
        let mut doc = document([paragraph([
            inline(kind::Code("a".into()), []).capture(&mut leaf),
        ])]).unwrap();
        let id = doc.blocks()[0];
        let mut selection = caret(pos(id, 1));
        let append = |offset| Edit::InsertText {
            at: TextBlockPosition { affinity: Affinity::Upstream, ..pos(id, offset) },
            text: "😀".into(),
        };
        let middle = || Edit::InsertText { at: pos(id, 1), text: "猫".into() };
        Transaction::new([append(1), middle()])
            .apply(&mut doc, Some(&mut selection)).unwrap();
        assert_eq!(selection, caret(pos(id, 3)));
        let committed = doc.clone();
        assert!(Transaction::new([append(3), append(5)])
            .apply(&mut doc, Some(&mut selection)).is_err());
        assert_eq!(doc, committed);
        assert_eq!(selection, caret(pos(id, 3)));
        Transaction::new([append(3), middle()])
            .apply(&mut doc, Some(&mut selection)).unwrap();
        assert_eq!(doc.node(id).unwrap().children(), &[leaf.unwrap()]);
        assert!(doc.node(leaf.unwrap()).unwrap().is_kind(kind::Code("a猫猫😀😀".into())));
        assert_eq!(selection, caret(pos(id, 5)));
    }

    #[test]
    fn insertion_sequence_moves_coincident_endpoints_by_affinity() {
        let mut doc = document([paragraph([text("ab")]), paragraph([text("c")])]).unwrap();
        let a = doc.blocks()[0];
        let b = doc.blocks()[1];
        let up = |offset| TextBlockPosition { affinity: Affinity::Upstream, ..pos(a, offset) };
        let mut selection = BlockSpan::new(up(1), pos(a, 1));
        let insert = |at, value: &str| Edit::InsertText { at, text: value.into() };
        Transaction::new([insert(pos(a, 1), "猫😀"), insert(pos(b, 0), "x")])
            .apply(&mut doc, Some(&mut selection)).unwrap();
        assert_eq!(selection, BlockSpan::new(up(1), pos(a, 3)));
        assert!(Transaction::new([insert(pos(a, 0), "x"), insert(pos(b, 3), "y")])
            .apply(&mut doc, Some(&mut selection)).is_err());
        assert_eq!(selection, BlockSpan::new(up(1), pos(a, 3)));
        Transaction::new([insert(pos(a, 0), "界"), insert(up(4), "e\u{301}")])
            .apply(&mut doc, Some(&mut selection)).unwrap();
        assert_eq!(selection, BlockSpan::new(up(2), pos(a, 6)));
    }

    #[test]
    fn code_deletion_maps_every_scalar_range_in_both_directions() {
        let source = "a猫😀e\u{301}";
        let original = document([
            block(kind::CodeBlock { language: Some("rs".into()), code: source.into() }, []),
            paragraph([text("b")]),
        ]).unwrap();
        let id = original.blocks()[0];
        let other = pos(original.blocks()[1], 1);
        let len = source.chars().count();
        for a in 0..=len + 1 {
            for b in 0..=len + 2 {
                let mut doc = original.clone();
                let span = BlockSpan::new(pos(id, a), pos(id, b));
                let mut selection = caret(other);
                let result = Transaction::new([Edit::Delete(span)])
                    .apply(&mut doc, Some(&mut selection));
                assert_eq!(selection, caret(other));
                if a > len || b > len {
                    assert!(matches!(result, Err(EditError::Position(
                        PositionError::OffsetOutOfBounds { offset, len: size }
                    )) if size == len && offset == if a > len { a } else { b }));
                    assert_eq!(doc, original);
                    continue;
                }
                let changes = result.unwrap();
                let (start, end) = (a.min(b), a.max(b));
                let code = source.chars().take(start).chain(source.chars().skip(end)).collect();
                assert!(doc.node(id).unwrap().is_kind(kind::CodeBlock {
                    language: Some("rs".into()), code,
                }));
                assert_eq!(changes.0.len(), usize::from(start != end));
                for offset in 0..=len {
                    for affinity in [Affinity::Upstream, Affinity::Downstream] {
                        let p = TextBlockPosition { affinity, ..pos(id, offset) };
                        let next = offset.min(start) + offset.saturating_sub(end);
                        assert_eq!(changes.map_position(p).unwrap(), TextBlockPosition { offset: next, ..p });
                    }
                }
            }
        }
    }

    #[test]
    fn staged_code_delete_uses_inserted_text_and_rolls_back_late_errors() {
        let original = document([
            block(kind::CodeBlock { language: None, code: "ab".into() }, []),
            paragraph([text("other")]),
        ]).unwrap();
        let block = original.blocks()[0];
        let other = original.blocks()[1];
        let before = caret(pos(block, 2));
        for end in [2, 3] {
            let mut doc = original.clone();
            let mut selection = before;
            let result = Transaction::new([
                Edit::InsertText { at: pos(block, 1), text: "猫😀".into() },
                Edit::WrapInQuote(other),
                Edit::Delete(BlockSpan::new(pos(block, 4), pos(block, 2))),
                Edit::Delete(BlockSpan::new(pos(block, 1), pos(block, end))),
                Edit::InsertHardBreak(pos(block, 1)),
            ]).apply(&mut doc, Some(&mut selection));
            if end == 2 {
                let changes = result.unwrap();
                assert_eq!(doc.text_content(block).as_deref(), Some("a\n"));
                assert_eq!(selection, caret(pos(block, 2)));
                assert_eq!(selection, changes.map_selection(before).unwrap());
                assert_eq!(changes.0.len(), 4);
            } else {
                assert!(matches!(result, Err(EditError::Position(
                    PositionError::OffsetOutOfBounds { offset: 3, len: 2 }
                ))));
                assert_eq!(doc, original);
                assert_eq!(selection, before);
                assert_eq!(doc.unissued_node_ids().next(), original.unissued_node_ids().next());
            }
        }
    }

    #[test]
    fn code_delete_sequence_uses_the_last_committed_width() {
        let mut doc = document([
            block(kind::CodeBlock { language: Some("rust".into()), code: "a猫😀b".into() }, []),
            paragraph([text("p")]),
        ]).unwrap();
        let id = doc.blocks()[0];
        let p = doc.blocks()[1];
        let leaf = doc.node(p).unwrap().children()[0];
        let delete = |a, b| Edit::Delete(BlockSpan::new(pos(id, a), pos(id, b)));
        let mut selection = caret(pos(id, 4));
        Transaction::new([delete(3, 1), delete(2, 2)])
            .apply(&mut doc, Some(&mut selection)).unwrap();
        assert_eq!(doc.text_content(id).as_deref(), Some("ab"));
        assert_eq!(selection, caret(pos(id, 2)));
        let committed = doc.clone();
        let next = doc.unissued_node_ids().next().unwrap();
        let rejected = Transaction::new([Edit::WrapInQuote(p), delete(0, 1), delete(2, 0)]);
        assert!(matches!(
            rejected.apply(&mut doc, Some(&mut selection)),
            Err(EditError::Position(PositionError::OffsetOutOfBounds { offset: 2, len: 1 }))
        ));
        assert_eq!(doc, committed);
        assert_eq!(selection, caret(pos(id, 2)));
        Transaction::new([delete(2, 0), Edit::WrapInQuote(p), Edit::InsertHardBreak(pos(id, 0))])
            .apply(&mut doc, Some(&mut selection)).unwrap();
        assert_eq!(doc.blocks()[1], next);
        let NodeKind::CodeBlock(data) = doc.node(id).unwrap().kind() else { panic!() };
        assert_eq!(data.language.as_deref(), Some("rust"));
        assert_eq!(doc.node(p).unwrap().children(), &[leaf]);
        assert!(doc.node(leaf).unwrap().is_kind(kind::Text("p".into())));
        assert_eq!(doc.text_content(id).as_deref(), Some("\n"));
        assert_eq!(selection, caret(pos(id, 1)));
    }

    #[test]
    fn replacement_log_uses_each_code_blocks_last_committed_text() {
        let code = |s: &str| block(kind::CodeBlock { language: None, code: s.into() }, []);
        let mut doc = document([code("aaa"), code("猫😀猫")]).unwrap();
        let (a, b) = (doc.blocks()[0], doc.blocks()[1]);
        let up = |offset| TextBlockPosition { affinity: Affinity::Upstream, ..pos(b, offset) };
        let mut selection = BlockSpan::new(up(2), pos(a, 3));
        let replace = |node, s: &str| Edit::ReplaceNodeText { node, text: s.into() };
        let first = Transaction::new([replace(a, "aa")])
            .apply(&mut doc, Some(&mut selection)).unwrap();
        assert!(matches!(first.0.as_slice(), [
            crate::Change::Delete { block, start: 2, end: 3 }
        ] if *block == a));
        assert_eq!(selection, BlockSpan::new(up(2), pos(a, 2)));
        let before = (doc.clone(), selection);
        let rejected = Transaction::new([replace(b, "x"), Edit::InsertHardBreak(pos(b, 2))]);
        assert!(rejected.apply(&mut doc, Some(&mut selection)).is_err());
        assert_eq!((&doc, selection), (&before.0, before.1));

        let changes = Transaction::new([
            replace(b, "猫界猫"),
            Edit::Delete(BlockSpan::new(pos(a, 2), pos(a, 1))),
            replace(a, "aaa"),
            replace(b, "猫界猫"),
        ]).apply(&mut doc, Some(&mut selection)).unwrap();
        assert!(matches!(changes.0.as_slice(), [
            crate::Change::Delete { block: w, start: 1, end: 2 },
            crate::Change::Insert { block: x, offset: 1, len: 1 },
            crate::Change::Delete { block: y, start: 1, end: 2 },
            crate::Change::Insert { block: z, offset: 1, len: 2 },
        ] if (*w, *x, *y, *z) == (b, b, a, a)));
        assert_eq!(selection, BlockSpan::new(up(1), pos(a, 3)));
        assert_eq!(doc.text_content(a).as_deref(), Some("aaa"));
        assert_eq!(doc.text_content(b).as_deref(), Some("猫界猫"));
    }

    #[test]
    fn identical_records_keep_their_positions_across_noops_and_rollback() {
        let mut doc = document([
            block(kind::CodeBlock { language: None, code: "a猫".into() }, []),
        ]).unwrap();
        let id = doc.blocks()[0];
        let mut span = caret(pos(id, 2));
        let replace = |s: &str| Edit::ReplaceNodeText { node: id, text: s.into() };
        let mut log = Vec::new();
        for (i, batch) in [
            vec![replace("a😀"), replace("a😀"), replace("a界")],
            vec![replace("a猫"), Edit::InsertHardBreak(pos(id, 3))],
            vec![replace("a界")],
            vec![replace("a猫")],
        ].into_iter().enumerate() {
            let result = Transaction::new(batch).apply(&mut doc, Some(&mut span));
            if i == 1 {
                assert!(result.is_err());
                assert_eq!(doc.text_content(id).as_deref(), Some("a界"));
            } else {
                log.extend(result.unwrap().0);
            }
            assert_eq!(log.len(), [4, 4, 4, 6][i]);
        }
        for pair in log.chunks_exact(2) {
            assert!(matches!(pair, [
                crate::Change::Delete { block: a, start: 1, end: 2 },
                crate::Change::Insert { block: b, offset: 1, len: 1 },
            ] if *a == id && *b == id));
        }
        assert_eq!(doc.text_content(id).as_deref(), Some("a猫"));
    }

    #[test]
    fn replacement_can_reverse_then_collapse_a_selection() {
        let mut doc = document([
            block(kind::CodeBlock { language: None, code: "a猫b".into() }, []),
        ]).unwrap();
        let id = doc.blocks()[0];
        let up = |offset| TextBlockPosition { affinity: Affinity::Upstream, ..pos(id, offset) };
        let mut selection = BlockSpan::new(pos(id, 1), up(2));
        let replace = |s: &str| Transaction::new([
            Edit::ReplaceNodeText { node: id, text: s.into() },
        ]);
        replace("a😀界b").apply(&mut doc, Some(&mut selection)).unwrap();
        assert_eq!(selection, BlockSpan::new(pos(id, 3), up(1)));
        replace("ab").apply(&mut doc, Some(&mut selection)).unwrap();
        assert_eq!(selection, BlockSpan::new(pos(id, 1), up(1)));
        replace("a猫b").apply(&mut doc, Some(&mut selection)).unwrap();
        assert_eq!(selection, BlockSpan::new(pos(id, 2), up(1)));
    }

    #[test]
    fn nested_code_edits_keep_the_tree_after_a_rejected_wrap() {
        let mut doc = document([
            block(kind::BlockQuote, [
                paragraph([text("before")]),
                block(kind::CodeBlock { language: None, code: "a猫b".into() }, []),
                paragraph([text("after")]),
            ]),
            paragraph([text("outside")]),
        ]).unwrap();
        let roots = doc.blocks().to_vec();
        let quote = roots[0];
        let children = doc.node(quote).unwrap().children().to_vec();
        let code = children[1];
        let next = doc.unissued_node_ids().next();
        let mut selection = caret(pos(code, 1));
        Transaction::new([Edit::ReplaceNodeText { node: code, text: "a😀b".into() }])
            .apply(&mut doc, Some(&mut selection)).unwrap();
        let rejected = Transaction::new([Edit::WrapInQuote(roots[1]), Edit::InsertHardBreak(pos(code, 4))]);
        assert!(matches!(rejected.apply(&mut doc, Some(&mut selection)),
            Err(EditError::Position(PositionError::OffsetOutOfBounds { offset: 4, len: 3 }))));
        Transaction::new([
            Edit::Delete(BlockSpan::new(pos(code, 1), pos(code, 2))),
            Edit::InsertHardBreak(pos(code, 1)),
        ]).apply(&mut doc, Some(&mut selection)).unwrap();
        assert_eq!(doc.text_content(code).as_deref(), Some("a\nb"));
        assert_eq!(doc.blocks(), roots);
        assert_eq!(doc.node(quote).unwrap().children(), children);
        for id in children {
            assert_eq!(doc.node(id).unwrap().parent(), Some(quote));
        }
        assert_eq!(doc.unissued_node_ids().next(), next);
    }

    #[test]
    fn committed_wraps_preserve_sibling_order_across_a_rejected_move() {
        let mut doc = document([
            paragraph([text("left")]),
            paragraph([text("middle")]),
            paragraph([text("right")]),
            block(kind::List { kind: kind::ListKind::Bullet, tight: true }, [
                block(kind::ListItem, [paragraph([text("first")])]),
            ]),
            block(kind::CodeBlock { language: None, code: "x".into() }, []),
        ]).unwrap();
        let [left, middle, right, list, code] = *doc.blocks() else { panic!() };
        let first = doc.node(list).unwrap().children()[0];
        let ids: Vec<_> = doc.unissued_node_ids().take(4).collect();
        let mut selection = caret(pos(code, 1));
        Transaction::new([
            Edit::WrapInQuote(middle),
            Edit::WrapInList { block: middle, list: crate::ListTarget::New(kind::ListKind::Bullet) },
        ]).apply(&mut doc, Some(&mut selection)).unwrap();
        assert_eq!(doc.blocks(), &[left, ids[0], right, list, code]);
        assert_eq!(doc.node(ids[0]).unwrap().children(), &[ids[1]]);
        assert_eq!(doc.node(ids[1]).unwrap().children(), &[ids[2]]);
        let append = || Edit::WrapInList { block: middle, list: crate::ListTarget::Existing(list) };
        let rejected = Transaction::new([append(), Edit::InsertHardBreak(pos(code, 2))]);
        assert!(rejected.apply(&mut doc, Some(&mut selection)).is_err());
        assert_eq!(doc.node(ids[2]).unwrap().children(), &[middle]);
        assert_eq!(doc.node(list).unwrap().children(), &[first]);
        Transaction::new([append(), Edit::InsertHardBreak(pos(code, 1))])
            .apply(&mut doc, Some(&mut selection)).unwrap();
        assert_eq!(doc.blocks(), &[left, ids[0], right, list, code]);
        assert!(doc.node(ids[2]).unwrap().children().is_empty());
        assert_eq!(doc.node(list).unwrap().children(), &[first, ids[3]]);
        assert_eq!(doc.node(ids[3]).unwrap().children(), &[middle]);
    }

    #[test]
    fn later_batches_target_only_the_committed_list_after_id_reuse() {
        let mut doc = document([
            paragraph([text("one")]),
            paragraph([text("two")]),
            block(kind::CodeBlock { language: None, code: "x".into() }, []),
        ]).unwrap();
        let [a, b, code] = *doc.blocks() else { panic!() };
        let ids: Vec<_> = doc.unissued_node_ids().take(5).collect();
        let check_ids = |doc: &Document, issued: usize| {
            for (index, &id) in ids.iter().enumerate() {
                assert_eq!(doc.node(id).is_some(), index < issued);
            }
            assert_eq!(doc.unissued_node_ids().next(), Some(ids[issued]));
        };
        let mut selection = caret(pos(code, 1));
        check_ids(&doc, 0);
        let create = || Edit::WrapInList {
            block: a, list: crate::ListTarget::New(kind::ListKind::Bullet),
        };
        let rejected = Transaction::new([create(), Edit::InsertHardBreak(pos(code, 2))]);
        assert!(rejected.apply(&mut doc, Some(&mut selection)).is_err());
        check_ids(&doc, 0);
        Transaction::new([Edit::WrapInQuote(a), create()])
            .apply(&mut doc, Some(&mut selection)).unwrap();
        assert!(doc.node(ids[0]).unwrap().is_kind(kind::BlockQuote));
        check_ids(&doc, 3);
        let committed = doc.clone();
        for invalid in [ids[0], ids[2], ids[4], a, code] {
            let rejected = Transaction::new([
                Edit::InsertHardBreak(pos(code, 1)),
                Edit::WrapInQuote(b),
                Edit::WrapInList { block: b, list: crate::ListTarget::Existing(invalid) },
            ]);
            assert!(rejected.apply(&mut doc, Some(&mut selection)).is_err());
            assert_eq!(doc, committed);
            assert_eq!(selection, caret(pos(code, 1)));
            check_ids(&doc, 3);
        }
        let list = ids[1];
        let append = || Edit::WrapInList { block: b, list: crate::ListTarget::Existing(list) };
        let rejected = Transaction::new([append(), Edit::InsertHardBreak(pos(code, 2))]);
        assert!(rejected.apply(&mut doc, Some(&mut selection)).is_err());
        check_ids(&doc, 3);
        assert_eq!(doc.node(list).unwrap().children(), &[ids[2]]);
        Transaction::new([Edit::InsertHardBreak(pos(code, 1)), append()])
            .apply(&mut doc, Some(&mut selection)).unwrap();
        for &id in &ids[..3] {
            assert_eq!(doc.node(id).unwrap().kind(), committed.node(id).unwrap().kind());
        }
        assert_eq!(committed.node(list).unwrap().children(), &[ids[2]]);
        assert_eq!(doc.blocks(), &[ids[0], code]);
        assert_eq!(doc.node(list).unwrap().children(), &[ids[2], ids[3]]);
        assert_eq!(doc.node(b).unwrap().parent(), Some(ids[3]));
        check_ids(&doc, 4);
        assert_eq!(selection, caret(pos(code, 2)));
    }

    #[test]
    fn same_batch_list_target_must_already_be_a_list() {
        let mut doc = document([
            paragraph([text("one")]),
            paragraph([text("two")]),
            block(kind::CodeBlock { language: None, code: "x".into() }, []),
        ]).unwrap();
        let [a, b, code] = *doc.blocks() else { panic!() };
        let ids: Vec<_> = doc.unissued_node_ids().take(5).collect();
        let original = doc.clone();
        let mut selection = caret(pos(code, 1));
        let create = || Edit::WrapInList {
            block: a, list: crate::ListTarget::New(kind::ListKind::Bullet),
        };
        let append = |list| Edit::WrapInList { block: b, list: crate::ListTarget::Existing(list) };
        for edits in [
            vec![append(ids[1]), create()],
            vec![create(), append(ids[1])],
            vec![create(), append(ids[0]), Edit::InsertHardBreak(pos(code, 2))],
        ] {
            assert!(Transaction::new(edits).apply(&mut doc, Some(&mut selection)).is_err());
            assert_eq!(doc, original);
            assert_eq!(selection, caret(pos(code, 1)));
            assert_eq!(doc.unissued_node_ids().next(), Some(ids[0]));
        }
        Transaction::new([
            Edit::WrapInQuote(a), create(), Edit::InsertHardBreak(pos(code, 1)), append(ids[1]),
        ]).apply(&mut doc, Some(&mut selection)).unwrap();
        assert!(doc.node(ids[0]).unwrap().is_kind(kind::BlockQuote));
        assert_eq!(
            doc.node(ids[1]).unwrap().kind(),
            &NodeKind::List(kind::List { kind: kind::ListKind::Bullet, tight: true }),
        );
        assert!(doc.node(ids[2]).unwrap().is_kind(kind::ListItem));
        assert!(doc.node(ids[3]).unwrap().is_kind(kind::ListItem));
        assert_eq!(doc.blocks(), &[ids[0], code]);
        assert_eq!(doc.node(ids[0]).unwrap().children(), &[ids[1]]);
        assert_eq!(doc.node(ids[1]).unwrap().children(), &[ids[2], ids[3]]);
        assert_eq!(doc.node(a).unwrap().parent(), Some(ids[2]));
        assert_eq!(doc.node(b).unwrap().parent(), Some(ids[3]));
        assert_eq!(doc.unissued_node_ids().next(), Some(ids[4]));
        assert_eq!(selection, caret(pos(code, 2)));
    }

    #[test]
    fn invalid_wrap_sources_roll_back_before_a_later_valid_wrap() {
        let mut doc = document([
            paragraph([text("one")]),
            block(kind::CodeBlock { language: None, code: "x".into() }, []),
        ]).unwrap();
        let [p, code] = *doc.blocks() else { panic!() };
        let leaf = doc.node(p).unwrap().children()[0];
        let ids: Vec<_> = doc.unissued_node_ids().take(5).collect();
        let mut selection = caret(pos(code, 1));
        Transaction::new([Edit::WrapInList {
            block: p, list: crate::ListTarget::New(kind::ListKind::Bullet),
        }]).apply(&mut doc, Some(&mut selection)).unwrap();
        let committed = doc.clone();
        // ids[2] is the quote staged in each attempt. ids[4] is still unissued.
        for invalid in [leaf, code, ids[0], ids[1], ids[2], ids[4]] {
            for edit in [
                Edit::WrapInQuote(invalid),
                Edit::WrapInList { block: invalid, list: crate::ListTarget::Existing(ids[0]) },
                Edit::WrapInList { block: invalid, list: crate::ListTarget::New(kind::ListKind::Bullet) },
            ] {
                let batch = Transaction::new([
                    Edit::InsertHardBreak(pos(code, 1)), Edit::WrapInQuote(p), edit,
                ]);
                assert!(batch.apply(&mut doc, Some(&mut selection)).is_err());
                assert_eq!(doc, committed);
                assert_eq!(doc.unissued_node_ids().next(), Some(ids[2]));
                assert_eq!(selection, caret(pos(code, 1)));
            }
        }
        Transaction::new([Edit::WrapInQuote(p), Edit::InsertHardBreak(pos(code, 1))])
            .apply(&mut doc, Some(&mut selection)).unwrap();
        assert_eq!(doc.node(ids[1]).unwrap().children(), &[ids[2]]);
        assert_eq!(doc.node(ids[2]).unwrap().children(), &[p]);
        assert_eq!(selection, caret(pos(code, 2)));
    }

    #[test]
    fn different_tracked_selections_observe_the_same_code_transactions() {
        let mut left = document([
            paragraph([text("title")]),
            block(kind::CodeBlock { language: None, code: "a猫b".into() }, []),
        ]).unwrap();
        let mut right = left.clone();
        let [p, code] = *left.blocks() else { panic!() };
        let mut x = caret(pos(code, 1));
        let mut y = BlockSpan::new(
            TextBlockPosition { affinity: Affinity::Upstream, ..pos(code, 1) },
            pos(p, 2),
        );
        let batches = || [
            Transaction::new([Edit::ReplaceNodeText { node: code, text: "a😀界b".into() }]),
            Transaction::new([Edit::InsertHardBreak(pos(code, 0)), Edit::WrapInQuote(code)]),
            Transaction::new([Edit::WrapInQuote(p), Edit::InsertHardBreak(pos(code, 3))]),
        ];
        for (i, (a, b)) in batches().into_iter().zip(batches()).enumerate() {
            let (old_x, old_y) = (x, y);
            let first = a.apply(&mut left, Some(&mut x));
            let second = b.apply(&mut right, Some(&mut y));
            assert_eq!(left, right);
            assert_eq!(left.unissued_node_ids().next(), right.unissued_node_ids().next());
            if i == 1 {
                assert!(first.is_err() && second.is_err());
                assert_eq!((x, y), (old_x, old_y));
            } else {
                assert_eq!(first.unwrap().map_selection(old_y).unwrap(), y);
                assert_eq!(second.unwrap().map_selection(old_x).unwrap(), x);
            }
        }
        assert_eq!(x, caret(pos(code, 4)));
        assert_eq!(y.anchor().offset, 1);
        assert_eq!(y.focus(), pos(p, 2));
    }

    #[test]
    fn wraps_without_code_preserve_independent_selections_and_emit_no_records() {
        let mut left = document([paragraph([text("猫")]), paragraph([text("ab")])]).unwrap();
        let mut right = left.clone();
        let [a, b] = *left.blocks() else { panic!() };
        let mut x = caret(pos(a, 1));
        let mut y = BlockSpan::new(pos(b, 2), pos(a, 0));
        let original = (x, y);
        let wrap = || Transaction::new([
            Edit::WrapInQuote(a),
            Edit::WrapInList { block: b, list: crate::ListTarget::New(kind::ListKind::Bullet) },
        ]);
        for (doc, selection) in [(&mut left, &mut x), (&mut right, &mut y)] {
            let changes = wrap().apply(doc, Some(selection)).unwrap();
            assert!(changes.changes().is_empty());
            for (block, len) in [(a, 1), (b, 2)] {
                for offset in 0..=len {
                    for affinity in [Affinity::Upstream, Affinity::Downstream] {
                        let p = TextBlockPosition { block, offset, affinity };
                        assert_eq!(changes.map_position(p).unwrap(), p);
                        caret(p).validate(doc).unwrap();
                    }
                }
            }
            let before = doc.clone();
            let rejected = Transaction::new([
                Edit::WrapInQuote(a),
                Edit::WrapInList { block: b, list: crate::ListTarget::Existing(a) },
            ]);
            assert!(rejected.apply(doc, Some(selection)).is_err());
            assert_eq!(*doc, before);
            assert_eq!(doc.unissued_node_ids().next(), before.unissued_node_ids().next());
        }
        assert_eq!(left, right);
        assert_eq!((x, y), original);
    }

    #[test]
    fn committed_changes_skip_other_blocks_even_after_a_staged_edit_there() {
        let mut doc = document([
            paragraph([text("猫")]),
            block(kind::CodeBlock { language: None, code: "a".into() }, []),
            block(kind::CodeBlock { language: Some("rust".into()), code: "old".into() }, []),
        ]).unwrap();
        let [p, edited, other] = *doc.blocks() else { panic!() };
        let mut selection = BlockSpan::new(pos(other, 1), pos(p, 0));
        Transaction::new([Edit::ReplaceNodeText { node: other, text: "😀b".into() }])
            .apply(&mut doc, Some(&mut selection)).unwrap();
        let before = doc.clone();
        let initial = selection;
        let rejected = Transaction::new([
            Edit::InsertHardBreak(pos(other, 0)),
            Edit::WrapInQuote(edited),
        ]);
        assert!(rejected.apply(&mut doc, Some(&mut selection)).is_err());
        assert_eq!(doc, before);
        assert_eq!(selection, initial);

        let changes = Transaction::new([
            Edit::ReplaceNodeText { node: edited, text: "界😀".into() },
            Edit::WrapInQuote(p),
        ]).apply(&mut doc, Some(&mut selection)).unwrap();
        assert_eq!(selection, initial);
        assert_eq!(changes.changes().len(), 2);
        assert_eq!(doc.node(other).unwrap().kind(), before.node(other).unwrap().kind());
        assert_eq!(doc.node(p).unwrap().kind(), before.node(p).unwrap().kind());
        assert_ne!(doc.node(p).unwrap().parent(), before.node(p).unwrap().parent());
        for (block, len) in [(other, 2), (p, 1)] {
            for offset in 0..=len {
                for affinity in [Affinity::Upstream, Affinity::Downstream] {
                    let at = TextBlockPosition { block, offset, affinity };
                    for i in 0..=changes.changes().len() {
                        assert_eq!(crate::remap::apply(&changes.changes()[..i], at).unwrap(), at);
                    }
                    caret(at).validate(&doc).unwrap();
                }
            }
        }
    }

    #[test]
    fn code_replacement_records_reconstruct_text_from_inserted_slices() {
        let samples = ["", "a", "aaaa", "aaa", "猫😀b", "猫界b", "猫b", "e\u{301}\nb"];
        for old in samples {
            for new in samples {
                let mut doc = document([
                    block(kind::CodeBlock { language: None, code: old.into() }, []),
                ]).unwrap();
                let id = doc.blocks()[0];
                let mut selection = caret(pos(id, 0));
                let changes = Transaction::new([
                    Edit::ReplaceNodeText { node: id, text: new.into() },
                ]).apply(&mut doc, Some(&mut selection)).unwrap();
                let mut replay: Vec<_> = old.chars().collect();
                let target: Vec<_> = new.chars().collect();
                assert!(changes.changes().len() <= 2);
                for change in changes.changes() {
                    match *change {
                        crate::Change::Delete { block, start, end } => {
                            assert_eq!(block, id);
                            assert!(start < end);
                            replay.drain(start..end);
                        }
                        crate::Change::Insert { block, offset, len } => {
                            assert_eq!(block, id);
                            assert!(len > 0);
                            replay.splice(offset..offset, target[offset..offset + len].iter().copied());
                        }
                        _ => panic!("unexpected replacement record"),
                    }
                }
                assert_eq!(replay, target);
                assert_eq!(doc.text_content(id).as_deref(), Some(new));
            }
        }
    }

    #[test]
    fn replay_direct_edits_from_each_record_and_its_input() {
        let mut doc = document([
            block(kind::CodeBlock { language: None, code: "a猫😀".into() }, []),
            paragraph([text("abc")]),
            paragraph([inline(kind::Code("abc".into()), [])]),
        ]).unwrap();
        let [code, p, inline] = *doc.blocks() else { panic!() };
        let mut selection = caret(pos(code, 1));
        for (id, edit, input) in [
            (code, Edit::InsertText { at: pos(code, 1), text: "e\u{301}".into() }, "e\u{301}"),
            (code, Edit::InsertHardBreak(pos(code, 3)), "\n"),
            (code, Edit::Delete(BlockSpan::new(pos(code, 5), pos(code, 1))), ""),
            (code, Edit::Delete(caret(pos(code, 1))), ""),
            (code, Edit::InsertText { at: pos(code, 0), text: "".into() }, ""),
            (p, Edit::InsertText { at: pos(p, 1), text: "猫".into() }, "猫"),
            (inline, Edit::InsertText { at: pos(inline, 1), text: "😀".into() }, "😀"),
        ] {
            let mut replay: Vec<_> = doc.text_content(id).unwrap().chars().collect();
            let changes = Transaction::new([edit]).apply(&mut doc, Some(&mut selection)).unwrap();
            match changes.changes() {
                [] => assert!(input.is_empty()),
                [crate::Change::Insert { block, offset, len }] => {
                    assert_eq!(*block, id);
                    assert_eq!(*len, input.chars().count());
                    replay.splice(*offset..*offset, input.chars());
                }
                [crate::Change::Delete { block, start, end }] => {
                    assert_eq!(*block, id);
                    assert!(start < end);
                    replay.drain(*start..*end);
                }
                _ => panic!("unexpected direct edit records"),
            }
            assert_eq!(replay.into_iter().collect::<String>(), doc.text_content(id).unwrap());
        }
    }

    fn replacement_record_count(old: &[char], value: &str) -> usize {
        let new: Vec<_> = value.chars().collect();
        let prefix = old.iter().zip(&new).take_while(|(a, b)| a == b).count();
        let suffix = old[prefix..].iter().rev().zip(new[prefix..].iter().rev())
            .take_while(|(a, b)| a == b).count();
        usize::from(old.len() > prefix + suffix) + usize::from(new.len() > prefix + suffix)
    }

    #[test]
    fn replay_code_batch_prefixes_without_reading_intermediate_text() {
        let original = document([
            block(kind::CodeBlock { language: None, code: "a猫b".into() }, []),
            block(kind::CodeBlock { language: None, code: "xy".into() }, []),
            paragraph([text("title")]),
        ]).unwrap();
        let [id, other, p] = *original.blocks() else { panic!() };
        let edits = || [
            Edit::InsertText { at: pos(id, 1), text: "😀".into() },
            Edit::ReplaceNodeText { node: other, text: "x猫y".into() },
            Edit::WrapInQuote(p),
            Edit::ReplaceNodeText { node: id, text: "a界b".into() },
            Edit::Delete(caret(pos(id, 2))),
            Edit::InsertHardBreak(pos(id, 2)),
            Edit::ReplaceNodeText { node: other, text: "x猫y".into() },
            Edit::WrapInList { block: p, list: crate::ListTarget::New(kind::ListKind::Bullet) },
            Edit::Delete(BlockSpan::new(pos(other, 0), pos(other, 1))),
            Edit::Delete(BlockSpan::new(pos(id, 3), pos(id, 1))),
        ];
        let (staged, staged_log) = Transaction::new(edits()).stage(&original).unwrap();
        let mut final_doc = original.clone();
        let initial = BlockSpan::new(pos(id, 2), pos(other, 1));
        let mut tracked = initial;
        let rejected = Transaction::new(edits().into_iter().chain([Edit::InsertHardBreak(pos(id, 3))]));
        assert!(rejected.apply(&mut final_doc, Some(&mut tracked)).is_err());
        assert_eq!(final_doc, original);
        assert_eq!(tracked, initial);

        let flat = Transaction::new(edits()).apply(&mut final_doc, Some(&mut tracked)).unwrap();
        assert_eq!(final_doc, staged);
        assert_eq!(flat.changes().len(), staged_log.changes().len());
        assert_eq!(staged_log.map_selection(initial).unwrap(), tracked);
        assert_eq!(flat.map_selection(initial).unwrap(), tracked);
        let mut consumed = 0;
        let mut texts = std::collections::HashMap::from([
            (id, "a猫b".chars().collect::<Vec<_>>()),
            (other, "xy".chars().collect()),
        ]);
        for (i, edit) in edits().into_iter().enumerate() {
            let mut doc = original.clone();
            let mut selection = caret(pos(id, 0));
            let changes = Transaction::new(edits().into_iter().take(i + 1))
                .apply(&mut doc, Some(&mut selection)).unwrap();
            let target_id = match &edit {
                Edit::InsertText { at, .. } | Edit::InsertHardBreak(at) => at.block,
                Edit::ReplaceNodeText { node, .. } => *node,
                Edit::Delete(span) => span.anchor().block,
                Edit::WrapInQuote(_) | Edit::WrapInList { .. } => {
                    assert_eq!(changes.changes().len(), consumed);
                    for (&block, chars) in &texts {
                        assert_eq!(chars.iter().collect::<String>(), doc.text_content(block).unwrap());
                    }
                    continue;
                }
                _ => panic!("unexpected edit"),
            };
            let replay = texts.get_mut(&target_id).unwrap();
            let count = match &edit {
                Edit::InsertText { text, .. } => usize::from(!text.is_empty()),
                Edit::InsertHardBreak(_) => 1,
                Edit::Delete(span) => usize::from(span.anchor().offset != span.focus().offset),
                Edit::ReplaceNodeText { text, .. } => replacement_record_count(replay, text),
                _ => panic!("unexpected edit"),
            };
            let next = consumed + count;
            assert_eq!(changes.changes().len(), next);
            for record in &flat.changes()[consumed..next] {
                match *record {
                    crate::Change::Delete { block, start, end } => {
                        assert_eq!(block, target_id);
                        replay.drain(start..end);
                    }
                    crate::Change::Insert { block, offset, len } => {
                        assert_eq!(block, target_id);
                        let input: Vec<_> = match &edit {
                            Edit::InsertText { text, .. } => text.chars().collect(),
                            Edit::InsertHardBreak(_) => vec!['\n'],
                            Edit::ReplaceNodeText { text, .. } =>
                                text.chars().skip(offset).take(len).collect(),
                            _ => panic!("unexpected insertion"),
                        };
                        assert_eq!(input.len(), len);
                        replay.splice(offset..offset, input);
                    }
                    _ => panic!("unexpected code record"),
                }
            }
            consumed = next;
            for (&block, chars) in &texts {
                assert_eq!(chars.iter().collect::<String>(), doc.text_content(block).unwrap());
            }
        }
        assert_eq!(consumed, flat.changes().len());
        assert_eq!(final_doc.text_content(id).as_deref(), Some("ab"));
        assert_eq!(final_doc.text_content(other).as_deref(), Some("猫y"));
    }

    #[test]
    fn replay_across_commits_skips_a_failed_batch_between_writes() {
        let code = |s: &str| block(kind::CodeBlock { language: None, code: s.into() }, []);
        let mut doc = document([code("abc"), code("xy"), paragraph([text("p")])]).unwrap();
        let [a, b, p] = *doc.blocks() else { panic!() };
        let mut span = BlockSpan::new(pos(a, 1), pos(b, 2));
        let mut texts = std::collections::HashMap::from([
            (a, "abc".chars().collect::<Vec<_>>()),
            (b, "xy".chars().collect()),
        ]);
        let replace = |node, s: &str| Edit::ReplaceNodeText { node, text: s.into() };
        let initial = span;
        let batches = || [
            vec![replace(a, "a😀c")],
            vec![replace(a, "lost"), Edit::InsertHardBreak(pos(b, 3))],
            vec![Edit::WrapInQuote(p), replace(b, "猫xy")],
            vec![replace(a, "a😀")],
            vec![replace(b, "猫xy")],
        ];
        let mut flat = Vec::new();
        let mut checkpoints = Vec::new();
        for batch in batches() {
            let result = Transaction::new(batch).apply(&mut doc, Some(&mut span));
            let ok = result.is_ok();
            if let Ok(changes) = result {
                flat.extend(changes.0);
            }
            checkpoints.push((doc.clone(), span, ok, flat.len()));
        }
        let mut consumed = 0;
        for (batch, (expected, selection, ok, end)) in batches().into_iter().zip(checkpoints) {
            // The only fallible edit here is a hard break on the other block.
            let accepted = batch.iter().all(|edit| match edit {
                Edit::InsertHardBreak(at) => at.offset <= texts[&at.block].len(),
                _ => true,
            });
            assert_eq!(accepted, ok);
            if accepted {
                for edit in batch {
                    let Edit::ReplaceNodeText { node: target, text: value } = edit else { continue };
                    let replay = texts.get_mut(&target).unwrap();
                    let next = consumed + replacement_record_count(replay, &value);
                    for change in &flat[consumed..next] {
                        match *change {
                            crate::Change::Delete { block, start, end } => {
                                assert_eq!(block, target);
                                replay.drain(start..end);
                            }
                            crate::Change::Insert { block, offset, len } => {
                                assert_eq!(block, target);
                                replay.splice(offset..offset, value.chars().skip(offset).take(len));
                            }
                            _ => panic!("unexpected replacement record"),
                        }
                    }
                    consumed = next;
                }
            }
            assert_eq!(consumed, end);
            let map = |at| crate::remap::apply(&flat[..consumed], at).unwrap();
            assert_eq!(BlockSpan::new(map(initial.anchor()), map(initial.focus())), selection);
            for (&id, chars) in &texts {
                assert_eq!(chars.iter().collect::<String>(), expected.text_content(id).unwrap());
            }
        }
        assert_eq!(consumed, flat.len());
    }

    fn caret(at: TextBlockPosition) -> BlockSpan {
        BlockSpan::caret(at)
    }

    #[test]
    fn direct_replacement_matches_staging_for_nested_unicode_text() {
        let mut leaf = None;
        let original = document([paragraph([
            text("猫"),
            strong([text("a😀b").capture(&mut leaf)]),
            text("!"),
        ])])
        .unwrap();
        let block = original.blocks()[0];
        for value in ["", "a😀b", "a界界b", "😀"] {
            let replace = || Transaction::new([Edit::ReplaceNodeText {
                node: leaf.unwrap(),
                text: value.into(),
            }]);
            let (preview, expected) = replace().stage(&original).unwrap();
            let mut doc = original.clone();
            let actual = replace().apply(&mut doc, None).unwrap();
            assert_eq!(doc, preview);
            for offset in 0..=5 {
                for affinity in [Affinity::Upstream, Affinity::Downstream] {
                    let at = TextBlockPosition { block, offset, affinity };
                    assert_eq!(actual.map_position(at), expected.map_position(at));
                }
            }
        }
        let mut doc = original.clone();
        let invalid = Edit::ReplaceNodeText { node: block, text: "invalid".into() };
        assert!(matches!(
            Transaction::new([invalid]).apply(&mut doc, None),
            Err(EditError::IncompatibleBlockContents)
        ));
        assert_eq!(doc, original);
    }

    #[test]
    fn selected_replacement_matches_preview_and_rejects_invalid_endpoints() {
        let (mut visible, mut hidden) = (None, None);
        let image = kind::Image { url: "cat.png".into(), title: None };
        let original = document([
            paragraph([
                strong([text("a😀b").capture(&mut visible)]),
                inline(image, [text("cat").capture(&mut hidden)]),
            ]),
            paragraph([text("next")]),
            paragraph([text("終😀点!")]),
        ])
        .unwrap();
        let block = original.blocks()[0];
        let mut positions = Vec::new();
        for &block in original.blocks() {
            for offset in 0..=4 {
                for affinity in [Affinity::Upstream, Affinity::Downstream] {
                    positions.push(TextBlockPosition { block, offset, affinity });
                }
            }
        }
        for node in [visible.unwrap(), hidden.unwrap()] {
            for value in ["", "a😀b", "a猫猫b"] {
                let replace = || Transaction::new([Edit::ReplaceNodeText { node, text: value.into() }]);
                let (preview, expected) = replace().stage(&original).unwrap();
                for &anchor in &positions {
                    for &focus in &positions {
                        let mut doc = original.clone();
                        let before = BlockSpan::new(anchor, focus);
                        let mut selection = before;
                        let changes = replace().apply(&mut doc, Some(&mut selection)).unwrap();
                        assert_eq!(doc, preview);
                        assert_eq!(selection, expected.map_selection(before).unwrap());
                        assert_eq!(selection, changes.map_selection(before).unwrap());
                        selection.validate(&doc).unwrap();
                        if Some(node) == hidden || anchor.block != block {
                            assert_eq!(selection.anchor(), anchor);
                        }
                        if Some(node) == hidden || focus.block != block {
                            assert_eq!(selection.focus(), focus);
                        }
                    }
                }
                let mut doc = original.clone();
                let invalid = BlockSpan::new(pos(block, 2), pos(block, 5));
                let mut selection = invalid;
                assert!(matches!(
                    replace().apply(&mut doc, Some(&mut selection)),
                    Err(EditError::Position(PositionError::OffsetOutOfBounds { offset: 5, len: 4 }))
                ));
                assert_eq!(doc, original);
                assert_eq!(selection, invalid);
            }
        }
    }

    #[test]
    fn wrapping_between_insertions_preserves_both_cursor_changes() {
        let mut doc = document([paragraph([text("ab")])]).unwrap();
        let block = doc.blocks()[0];
        let original = caret(pos(block, 1));
        let mut selection = original;
        let changes = Transaction::new([
            Edit::InsertText { at: pos(block, 0), text: "猫".into() },
            Edit::WrapInQuote(block),
            Edit::InsertText { at: pos(block, 2), text: "😀".into() },
        ])
        .apply(&mut doc, Some(&mut selection))
        .unwrap();

        assert_eq!(doc.text_content(block).as_deref(), Some("猫a😀b"));
        assert!(doc.node(doc.blocks()[0]).unwrap().is_kind(kind::BlockQuote));
        assert_eq!(selection, caret(pos(block, 3)));
        assert_eq!(changes.map_selection(original).unwrap(), selection);
    }

    #[test]
    fn wrapping_keeps_selection_and_appends_to_an_existing_list_in_order() {
        let mut doc = document([paragraph([text("猫😀")]), paragraph([text("next")])]).unwrap();
        let (a, b) = (doc.blocks()[0], doc.blocks()[1]);
        let original = BlockSpan::new(pos(a, 2), pos(a, 1));
        let mut selection = original;
        Transaction::new([
            Edit::WrapInQuote(a),
            Edit::WrapInList { block: a, list: crate::ListTarget::New(kind::ListKind::Bullet) },
        ])
        .apply(&mut doc, Some(&mut selection))
        .unwrap();
        let quote = doc.blocks()[0];
        let list = doc.node(quote).unwrap().children()[0];
        assert!(doc.node(quote).unwrap().is_kind(kind::BlockQuote));
        assert_eq!(selection, original);

        Transaction::new([Edit::WrapInList { block: b, list: crate::ListTarget::Existing(list) }])
            .apply(&mut doc, Some(&mut selection))
            .unwrap();

        assert_eq!(doc.blocks(), &[quote]);
        let items = doc.node(list).unwrap().children();
        assert_eq!(items.len(), 2);
        assert_eq!(doc.node(items[0]).unwrap().children(), &[a]);
        assert_eq!(doc.node(items[1]).unwrap().children(), &[b]);
        assert_eq!(selection, original);
    }

    #[test]
    fn combined_records_follow_separate_transactions_across_a_rejection() {
        let mut leaf = None;
        let mut doc = document([
            paragraph([strong([text("ab").capture(&mut leaf)])]),
            paragraph([text("猫")]),
        ])
        .unwrap();
        let node = leaf.unwrap();
        let (a, b) = (doc.blocks()[0], doc.blocks()[1]);
        let original = BlockSpan::new(pos(b, 1), pos(a, 1));
        let saved = pos(a, 2);
        let mut selection = original;
        let mut cursor = saved;
        let mut records = Vec::new();
        let batches = [
            vec![Edit::ReplaceNodeText { node, text: "a😀界b".into() }],
            vec![
                Edit::WrapInQuote(b),
                Edit::WrapInList { block: b, list: crate::ListTarget::Existing(a) },
            ],
            vec![
                Edit::WrapInQuote(a),
                Edit::WrapInList { block: a, list: crate::ListTarget::New(kind::ListKind::Bullet) },
            ],
            vec![Edit::ReplaceNodeText { node, text: "😀界b".into() }],
        ];
        for (index, edits) in batches.into_iter().enumerate() {
            let result = Transaction::new(edits).apply(&mut doc, Some(&mut selection));
            if index == 1 {
                assert!(matches!(result, Err(EditError::IncompatibleBlockContents)));
                assert_eq!(doc.blocks(), &[a, b]);
            } else {
                let changes = result.unwrap();
                cursor = changes.map_position(cursor).unwrap();
                records.extend(changes.0);
            }
            selection.validate(&doc).unwrap();
            cursor.to_node_position(&doc).unwrap();
        }
        let combined = super::ChangeSet(records);
        assert_eq!(selection, BlockSpan::new(pos(b, 1), pos(a, 2)));
        assert_eq!(cursor, pos(a, 3));
        assert_eq!(combined.map_selection(original).unwrap(), selection);
        assert_eq!(combined.map_position(saved).unwrap(), cursor);
        assert_eq!(doc.text_content(a).as_deref(), Some("😀界b"));
    }

    #[test]
    fn initial_list_and_block_remain_usable_after_moves_and_rejection() {
        let mut leaf = None;
        let mut doc = document([
            paragraph([text("a").capture(&mut leaf)]),
            block(
                kind::List { kind: kind::ListKind::Bullet, tight: true },
                [block(kind::ListItem, [paragraph([text("first")])])],
            ),
        ])
        .unwrap();
        let (paragraph, list) = (doc.blocks()[0], doc.blocks()[1]);
        let node = leaf.unwrap();
        let append = || Edit::WrapInList {
            block: paragraph,
            list: crate::ListTarget::Existing(list),
        };
        let mut span = caret(pos(paragraph, 1));
        let ids: Vec<_> = doc.unissued_node_ids().take(4).collect();
        for (i, value) in ["a猫", "a猫😀"].into_iter().enumerate() {
            Transaction::new([
                Edit::WrapInQuote(paragraph),
                Edit::ReplaceNodeText { node, text: value.into() },
                append(),
            ])
            .apply(&mut doc, Some(&mut span))
            .unwrap();
            assert_eq!(doc.node(list).unwrap().children().len(), i + 2);
            let item = *doc.node(list).unwrap().children().last().unwrap();
            assert_eq!(item, ids[2 * i + 1]);
            assert_eq!(doc.node(paragraph).unwrap().parent(), Some(item));
            assert_eq!(doc.node(node).unwrap().parent(), Some(paragraph));
            let mut previous = None;
            for pair in ids[..2 * (i + 1)].chunks_exact(2) {
                assert_eq!(doc.node(pair[0]).unwrap().parent(), previous);
                assert_eq!(doc.node(pair[1]).unwrap().parent(), Some(list));
                previous = Some(pair[1]);
                assert!(doc.node(pair[0]).unwrap().is_kind(kind::BlockQuote));
                assert!(doc.node(pair[1]).unwrap().is_kind(kind::ListItem));
            }
            assert_eq!(doc.node(item).unwrap().children(), &[paragraph]);
            assert_eq!(span, caret(pos(paragraph, i + 2)));

            let before = doc.clone();
            let rejected = Transaction::new([
                append(),
                Edit::WrapInQuote(list),
            ])
            .apply(&mut doc, Some(&mut span));
            assert!(matches!(rejected, Err(EditError::IncompatibleBlockContents)));
            assert_eq!(doc, before);
            assert_eq!(span, caret(pos(paragraph, i + 2)));
        }
    }

    #[test]
    fn mixed_batch_keeps_each_replacement_and_rolls_back_on_late_failure() {
        let (mut left, mut right) = (None, None);
        let original = document([
            paragraph([strong([text("ab").capture(&mut left)])]),
            paragraph([text("猫").capture(&mut right)]),
        ])
        .unwrap();
        let (a, b) = (original.blocks()[0], original.blocks()[1]);
        let edits = || vec![
            Edit::ReplaceNodeText { node: left.unwrap(), text: "a😀界b".into() },
            Edit::WrapInQuote(a),
            Edit::ReplaceNodeText { node: right.unwrap(), text: "黒猫".into() },
            Edit::WrapInList { block: a, list: crate::ListTarget::New(kind::ListKind::Bullet) },
            Edit::ReplaceNodeText { node: left.unwrap(), text: "😀界b".into() },
        ];
        let before = BlockSpan::new(pos(b, 1), pos(a, 1));
        let mut doc = original.clone();
        let mut selection = before;
        let mut rejected = edits();
        rejected.push(Edit::WrapInList { block: b, list: crate::ListTarget::Existing(a) });
        assert!(matches!(
            Transaction::new(rejected).apply(&mut doc, Some(&mut selection)),
            Err(EditError::IncompatibleBlockContents)
        ));
        assert_eq!(doc, original);
        assert_eq!(doc.blocks(), &[a, b]);
        assert_eq!(selection, before);

        let changes = Transaction::new(edits()).apply(&mut doc, Some(&mut selection)).unwrap();
        assert_eq!(selection, BlockSpan::new(pos(b, 2), pos(a, 2)));
        assert_eq!(doc.text_content(a).as_deref(), Some("😀界b"));
        assert_eq!(doc.text_content(b).as_deref(), Some("黒猫"));
        let mut untracked = original.clone();
        let log = Transaction::new(edits()).apply(&mut untracked, None).unwrap();
        assert_eq!(doc, untracked);
        assert_eq!(doc.blocks(), untracked.blocks());
        assert_eq!(log.map_selection(before).unwrap(), selection);
        let mut sequential = original;
        let mut saved = pos(a, 2);
        for edit in edits() {
            let step = Transaction::new([edit]).apply(&mut sequential, None).unwrap();
            saved = step.map_position(saved).unwrap();
        }
        assert_eq!(doc, sequential);
        assert_eq!(changes.map_position(pos(a, 2)).unwrap(), saved);
    }

    #[test]
    fn invalid_list_after_quote_leaves_selection_tree_and_next_id_intact() {
        let mut doc = document([paragraph([text("猫😀")])]).unwrap();
        let mut control = doc.clone();
        let block = doc.blocks()[0];
        let original = BlockSpan::new(pos(block, 2), pos(block, 1));
        let mut selection = original;
        let result = Transaction::new([
            Edit::WrapInQuote(block),
            Edit::WrapInList { block, list: crate::ListTarget::Existing(block) },
        ])
        .apply(&mut doc, Some(&mut selection));
        assert!(matches!(result, Err(EditError::IncompatibleBlockContents)));
        assert_eq!(selection, original);
        assert_eq!(doc, control);
        assert_eq!(doc.blocks(), &[block]);

        for tree in [&mut doc, &mut control] {
            Transaction::new([Edit::WrapInQuote(block)]).apply(tree, None).unwrap();
        }
        assert_eq!(doc.blocks(), control.blocks());
    }

    #[test]
    fn restored_diffs_and_deletions_follow_first_removal_order() {
        use crate::Change;
        let mut doc = document([
            paragraph([text("a")]),
            paragraph([text("b")]),
            paragraph([]),
            paragraph([]),
        ])
        .unwrap();
        let ids = doc.blocks();
        let (a, b, c, d) = (ids[0], ids[1], ids[2], ids[3]);
        let leaf_a = doc.node(a).unwrap().children()[0];
        let leaf_b = doc.node(b).unwrap().children()[0];
        let mut edits = vec![
            Edit::RemoveNode(d),
            Edit::RemoveNode(b),
            Edit::RemoveNode(c),
            Edit::RemoveNode(a),
        ];
        for (index, (id, leaf, value)) in [(a, leaf_a, "a猫"), (b, leaf_b, "b🐈")]
            .into_iter()
            .enumerate()
        {
            edits.push(Edit::InsertNode {
                id,
                parent: None,
                index,
                kind: kind::Paragraph.into(),
            });
            edits.push(Edit::InsertNode {
                id: leaf,
                parent: Some(id),
                index: 0,
                kind: kind::Text(value.into()).into(),
            });
        }
        let mut span = BlockSpan::new(pos(b, 1), pos(d, 0));
        let changes = Transaction::new(edits).apply(&mut doc, Some(&mut span)).unwrap();
        assert!(matches!(
            changes.changes(),
            [
                Change::Insert { block: first, offset: 1, len: 1 },
                Change::Insert { block: second, offset: 1, len: 1 },
                Change::RemoveBlock { block: third, into: Some(x) },
                Change::RemoveBlock { block: fourth, into: Some(y) },
            ] if (*first, *second, *third, *fourth) == (b, a, d, c)
                && *x == pos(a, 0) && *y == pos(a, 0)
        ));
        assert_eq!(span, BlockSpan::new(pos(b, 2), pos(a, 0)));
    }

    #[test]
    fn reusing_a_paragraph_id_for_a_thematic_break_moves_the_caret() {
        let mut doc = document([paragraph([text("cat")]), paragraph([])]).unwrap();
        let (block, other) = (doc.blocks()[0], doc.blocks()[1]);
        let mut selection = caret(pos(block, 2));

        Transaction::new([
            Edit::RemoveNode(block),
            Edit::InsertNode {
                id: block,
                parent: None,
                index: 0,
                kind: kind::ThematicBreak.into(),
            },
        ])
        .apply(&mut doc, Some(&mut selection))
        .unwrap();

        assert_eq!(doc.blocks(), &[block, other]);
        assert_eq!(selection, caret(pos(other, 0)));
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
    fn failed_focus_mapping_does_not_commit_a_mapped_anchor() {
        let mut doc = document([paragraph([text("a")]), paragraph([text("b")])]).unwrap();
        let (a, b) = (doc.blocks()[0], doc.blocks()[1]);
        let before = BlockSpan::new(pos(a, 1), pos(b, 1));
        let mut selection = before;
        let staged = document([paragraph([text("za")])]).unwrap();
        let changes = [
            crate::Change::Insert { block: a, offset: 0, len: 1 },
            crate::Change::RemoveBlock { block: b, into: None },
        ];

        let result = crate::commit::commit(&mut doc, Some(&mut selection), staged, &changes);

        assert_eq!(result, Err(b));
        assert_eq!(selection, before);
        assert_eq!(doc.blocks(), &[a, b]);
        assert_eq!(doc.text_content(a).as_deref(), Some("a"));
        assert_eq!(doc.text_content(b).as_deref(), Some("b"));
    }

    #[test]
    fn removal_falls_back_to_the_first_nested_paragraph_before_later_roots() {
        let mut nested = None;
        let mut doc = document([
            paragraph([text("old")]),
            block(kind::ThematicBreak, []),
            block(kind::BlockQuote, [paragraph([]).capture(&mut nested)]),
            paragraph([text("later")]),
        ])
        .unwrap();
        let removed = doc.blocks()[0];
        let mut selection = caret(pos(removed, 2));

        Transaction::new([Edit::RemoveNode(removed)])
            .apply(&mut doc, Some(&mut selection))
            .unwrap();

        assert_eq!(selection, caret(pos(nested.unwrap(), 0)));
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
