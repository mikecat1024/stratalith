mod history;
mod input_command;
pub use history::HistoryCommand;
pub use input_command::InputCommand;

use crate::{
    Affinity, BeforeEditPosition, BlockPosition, Document, EditError, PositionError, Selection,
    Transaction,
};
use history::History;

use std::time::Duration;

pub enum Command {
    Input(InputCommand),
    History(HistoryCommand),
}

/// Owns the document, selection, and local undo history for one editing session.
///
/// Timestamped consecutive insertions at a caret form one undo step when each insertion
/// occurs within 500 ms of the previous one. Moving the selection,
/// replacing a range, or applying a different edit starts a separate step.
/// Undo restores the original selection, including its direction and affinities.
/// Redo restores the caret left by the edit.
///
/// ```
/// use stratalith_core::builder::{document, paragraph};
/// use stratalith_core::{Affinity, BlockPosition, Command, EditorEngine, HistoryCommand, InputCommand, Selection};
///
/// let doc = document([paragraph([])])?;
/// let start = BlockPosition { block: doc.blocks()[0], offset: 0, affinity: Affinity::Downstream };
/// let mut editor = EditorEngine::new(doc, Selection::caret(start))?;
///
/// editor.execute(Command::Input(InputCommand::InsertText("OK".into())), editor.selection(), None)?;
/// editor.execute(Command::History(HistoryCommand::Undo), editor.selection(), None)?;
/// let selection_after_undo = editor.selection();
/// editor.execute(Command::History(HistoryCommand::Redo), editor.selection(), None)?;
///
/// assert_eq!(selection_after_undo, Selection::caret(start));
/// assert_eq!(editor.selection().focus.offset, 2);
/// # Ok::<(), Box<dyn std::error::Error>>(())
/// ```
pub struct EditorEngine {
    document: Document,
    selection: Selection,
    history: History,
}

struct EditStep {
    document: Document,
    after: Selection,
    typing_at: Option<Duration>,
}

impl EditStep {
    fn stage_transaction(
        document: &Document,
        transaction: Transaction,
        cursor: BlockPosition,
        resulting_caret_affinity: Affinity,
        typing_at: Option<Duration>,
    ) -> Result<EditStep, EditError> {
        let (document, changes) = transaction.stage(document)?;
        let mapped = changes
            .get_position_after_edits(BeforeEditPosition::new(cursor))
            .into_position();
        let after = Selection::caret(BlockPosition {
            affinity: resulting_caret_affinity,
            ..mapped
        });
        Ok(EditStep {
            document,
            after,
            typing_at,
        })
    }
}

impl EditorEngine {
    pub fn new(document: Document, selection: Selection) -> Result<Self, PositionError> {
        selection.range(&document)?;

        Ok(Self {
            document,
            selection,
            history: History::default(),
        })
    }

    pub fn document(&self) -> &Document {
        &self.document
    }

    pub fn selection(&self) -> Selection {
        self.selection
    }

    /// Report a caret move or range change that occurs between commands. Moving
    /// away and back still breaks a typing group, even though the next command
    /// sees the original caret. Reporting the same selection leaves the group intact.
    /// Selection changes themselves create no undo entry.
    pub fn set_selection(&mut self, selection: Selection) -> Result<(), PositionError> {
        if self.selection != selection {
            selection.range(&self.document)?;

            self.selection = selection;
            self.history.break_typing_group();
        }
        Ok(())
    }

    /// Records a replacement document and both selections in the undo history.
    /// The imported document receives fresh node IDs.
    /// `typing_at` uses the same monotonic clock and grouping rules as [`Self::execute`].
    ///
    /// ```
    /// use stratalith_core::{Affinity, BlockPosition, EditorEngine, Selection, builder};
    ///
    /// let original = builder::document([builder::paragraph([])])?;
    /// let replacement = builder::document([builder::paragraph([builder::text("a")])])?;
    /// let caret = |block, offset| Selection::caret(BlockPosition {
    ///     block, offset, affinity: Affinity::Downstream,
    /// });
    /// let before = caret(original.blocks()[0], 0);
    /// let after = caret(replacement.blocks()[0], 1);
    /// let mut editor = EditorEngine::new(original, before)?;
    ///
    /// editor.replace_document(before, &replacement, after, None)?;
    ///
    /// assert_eq!(editor.selection().focus.offset, 1);
    /// # Ok::<(), Box<dyn std::error::Error>>(())
    /// ```
    pub fn replace_document(
        &mut self,
        before: Selection,
        replacement: &Document,
        after: Selection,
        typing_at: Option<Duration>,
    ) -> Result<(), PositionError> {
        before.range(&self.document)?;
        after.range(replacement)?;
        let (document, after) = self.document.import_document(replacement, after);
        self.commit(
            before,
            EditStep {
                document,
                after,
                typing_at,
            },
        );
        Ok(())
    }

    /// Uses the host selection at dispatch. Undo and redo restore the selection
    /// recorded in history. The supplied selection must be valid in the current document.
    /// Returns true when the document was edited or a history entry restored.
    /// Errors and no-ops preserve the editor state and history.
    ///
    /// Supply elapsed time from a common monotonic origin to group consecutive typing.
    /// With `None`, a text insertion forms its own undo step.
    pub fn execute(
        &mut self,
        command: Command,
        selection: Selection,
        now: Option<Duration>,
    ) -> Result<bool, EditError> {
        if selection != self.selection {
            selection.range(&self.document)?;
        }
        let steps = match command {
            Command::Input(input) => input.prepare_edit(&self.document, selection, now)?,
            Command::History(command) => {
                return Ok(self
                    .history
                    .execute(command, &mut self.document, &mut self.selection));
            }
        };
        let changed = !steps.is_empty();
        let mut before = selection;
        for step in steps {
            self.commit(before, step);
            before = self.selection;
        }
        Ok(changed)
    }

    fn commit(&mut self, before: Selection, step: EditStep) {
        let before_document = std::mem::replace(&mut self.document, step.document);
        self.history
            .record(before_document, before, step.after, step.typing_at);
        self.selection = step.after;
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::builder::{block, document, paragraph, strong, text, text_block};
    use crate::{BlockKind, Edit, HeadingLevel, InlineKind, NodeId, NodeKind};

    mod scenarios;

    fn block_position(block: NodeId, offset: usize) -> BlockPosition {
        BlockPosition {
            block,
            offset,
            affinity: Affinity::Downstream,
        }
    }

    fn editor_at(document: Document, at: BlockPosition) -> EditorEngine {
        EditorEngine::new(document, Selection::caret(at)).unwrap()
    }

    fn assert_text(editor: &EditorEngine, id: NodeId, value: &str) {
        assert_eq!(
            editor.document.node(id).unwrap().kind(),
            &NodeKind::Inline(InlineKind::Text(value.into()))
        );
    }

    #[test]
    fn document_replacement_restores_the_imported_selection_on_redo() {
        let original = document([paragraph([text("old")])]).unwrap();
        let replacement = document([paragraph([text("€😀")])]).unwrap();
        let old_block = original.blocks()[0];
        let before = Selection::caret(block_position(old_block, 2));
        let new_block = replacement.blocks()[0];
        let after = Selection {
            anchor: block_position(new_block, 2),
            focus: block_position(new_block, 1),
        };
        let mut editor = EditorEngine::new(original, before).unwrap();
        editor
            .replace_document(before, &replacement, after, None)
            .unwrap();
        let imported = editor.selection();
        editor
            .execute(Command::History(HistoryCommand::Undo), imported, None)
            .unwrap();

        let redone = editor
            .execute(Command::History(HistoryCommand::Redo), before, None)
            .unwrap();

        assert!(redone);
        assert_eq!(editor.selection(), imported);
        assert_eq!((imported.anchor.offset, imported.focus.offset), (2, 1));
        assert_ne!(imported.anchor.block, old_block);
        assert!(editor.document().node(old_block).is_none());
        let paragraph = editor.document().node(imported.anchor.block).unwrap();
        assert_text(&editor, paragraph.children()[0], "€😀");
    }

    #[test]
    fn typing_groups_use_the_gap_since_the_last_insertion() {
        let doc = document([paragraph([])]).unwrap();
        let at = block_position(doc.blocks()[0], 0);
        let mut editor = editor_at(doc, at);

        for (text, millis) in [("a", 0), ("b", 500), ("c", 1000), ("d", 1501)] {
            editor
                .execute(
                    Command::Input(InputCommand::InsertText(text.into())),
                    editor.selection(),
                    Some(Duration::from_millis(millis)),
                )
                .unwrap();
        }
        editor
            .execute(
                Command::History(HistoryCommand::Undo),
                editor.selection(),
                None,
            )
            .unwrap();

        let after_first_undo = editor.document().edit_snapshot();
        let grouped = editor
            .execute(
                Command::History(HistoryCommand::Undo),
                editor.selection(),
                None,
            )
            .unwrap();
        let more = editor
            .execute(
                Command::History(HistoryCommand::Undo),
                editor.selection(),
                None,
            )
            .unwrap();

        assert_eq!(
            after_first_undo,
            document([paragraph([text("abc")])]).unwrap()
        );
        assert!(grouped);
        assert_eq!(editor.document(), &document([paragraph([])]).unwrap());
        assert!(!more);
    }

    #[test]
    fn untimed_typing_is_separate_from_both_neighbors() {
        let mut id = None;
        let doc = document([paragraph([text("x").capture(&mut id)])]).unwrap();
        let at = block_position(doc.blocks()[0], 1);
        let mut editor = editor_at(doc, at);
        let id = id.unwrap();

        for (text, time) in [
            ("a", Some(Duration::ZERO)),
            ("b", None),
            ("c", Some(Duration::ZERO)),
        ] {
            editor
                .execute(
                    Command::Input(InputCommand::InsertText(text.into())),
                    editor.selection(),
                    time,
                )
                .unwrap();
        }
        editor
            .execute(
                Command::History(HistoryCommand::Undo),
                editor.selection(),
                None,
            )
            .unwrap();
        let after_first_undo = editor.selection();
        editor
            .execute(
                Command::History(HistoryCommand::Undo),
                editor.selection(),
                None,
            )
            .unwrap();

        assert_eq!(after_first_undo.focus.offset, 3);
        assert_text(&editor, id, "xa");
    }

    #[test]
    fn consecutive_typing_at_a_formatting_boundary_stays_in_one_context_and_undo_step() {
        let mut bold_text = None;
        let doc = document([paragraph([
            strong([text("a").capture(&mut bold_text)]),
            text("b"),
        ])])
        .unwrap();
        let at = BlockPosition {
            affinity: Affinity::Upstream,
            ..block_position(doc.blocks()[0], 1)
        };
        let mut editor = editor_at(doc, at);
        let now = Some(Duration::ZERO);
        editor
            .execute(
                Command::Input(InputCommand::InsertText("€".into())),
                editor.selection(),
                now,
            )
            .unwrap();
        editor.set_selection(editor.selection()).unwrap();
        editor
            .execute(
                Command::Input(InputCommand::InsertText("😀".into())),
                editor.selection(),
                now,
            )
            .unwrap();
        let typed = editor.selection();

        editor
            .execute(
                Command::History(HistoryCommand::Undo),
                editor.selection(),
                None,
            )
            .unwrap();
        let before = editor.selection();
        let more = editor
            .execute(
                Command::History(HistoryCommand::Undo),
                editor.selection(),
                None,
            )
            .unwrap();
        editor
            .execute(
                Command::History(HistoryCommand::Redo),
                editor.selection(),
                None,
            )
            .unwrap();

        assert!(!more);
        assert_eq!(before, Selection::caret(at));
        assert_eq!(typed, Selection::caret(BlockPosition { offset: 3, ..at }));
        assert_eq!(editor.selection(), typed);
        assert_text(&editor, bold_text.unwrap(), "a€😀");
    }

    #[test]
    fn moving_the_caret_separates_typing_groups_and_redo_restores_the_edit_caret() {
        let doc = document([paragraph([])]).unwrap();
        let at = block_position(doc.blocks()[0], 0);
        let mut editor = editor_at(doc, at);
        let now = Some(Duration::ZERO);
        editor
            .execute(
                Command::Input(InputCommand::InsertText("a".into())),
                editor.selection(),
                now,
            )
            .unwrap();
        let id = editor.document.node(at.block).unwrap().children()[0];
        let after_a = editor.selection();
        editor.set_selection(Selection::caret(at)).unwrap();
        editor.set_selection(after_a).unwrap();
        editor
            .execute(
                Command::Input(InputCommand::InsertText("b".into())),
                editor.selection(),
                now,
            )
            .unwrap();
        let typed = editor.selection();
        editor.set_selection(Selection::caret(at)).unwrap();

        editor
            .execute(
                Command::History(HistoryCommand::Undo),
                editor.selection(),
                None,
            )
            .unwrap();
        assert_text(&editor, id, "a");
        assert_eq!(editor.selection(), after_a);

        editor
            .execute(
                Command::History(HistoryCommand::Redo),
                editor.selection(),
                None,
            )
            .unwrap();
        assert_text(&editor, id, "ab");
        assert_eq!(editor.selection(), typed);
    }

    #[test]
    fn replacing_a_backward_cross_paragraph_selection_is_one_undo_step() {
        let (mut a, mut b) = (None, None);
        let doc = document([
            paragraph([text("abc").capture(&mut a)]),
            paragraph([text("def").capture(&mut b)]),
        ])
        .unwrap();
        let (a, b) = (a.unwrap(), b.unwrap());
        let (left, right) = (doc.blocks()[0], doc.blocks()[1]);
        let selection = Selection {
            anchor: block_position(right, 2),
            focus: block_position(left, 1),
        };
        let mut editor = editor_at(doc, block_position(left, 0));

        editor
            .execute(
                Command::Input(InputCommand::InsertText("😀".into())),
                selection,
                None,
            )
            .unwrap();
        assert_eq!(editor.document.blocks(), &[left]);
        assert_text(&editor, a, "a😀f");
        assert_eq!(editor.selection().focus.offset, 2);

        editor
            .execute(
                Command::History(HistoryCommand::Undo),
                editor.selection(),
                None,
            )
            .unwrap();
        assert_eq!(editor.document.blocks(), &[left, right]);
        assert_text(&editor, a, "abc");
        assert_text(&editor, b, "def");
        assert_eq!(editor.selection(), selection);
    }

    #[stratalith_macros::stratest]
    #[case::backspace(Command::Input(InputCommand::Backspace), "ao", 1)]
    #[case::delete(Command::Input(InputCommand::Delete), "a😀", 2)]
    fn directional_deletion_at_a_caret_removes_one_scalar(
        #[case] command: Command,
        #[case] expected: &str,
        #[case] offset: usize,
    ) {
        let mut id = None;
        let doc = document([paragraph([text("a😀o").capture(&mut id)])]).unwrap();
        let at = block_position(doc.blocks()[0], 2);
        let mut editor = editor_at(doc, at);

        editor.execute(command, editor.selection(), None).unwrap();

        assert_text(&editor, id.unwrap(), expected);
        assert_eq!(
            editor.selection(),
            Selection::caret(BlockPosition { offset, ..at })
        );
    }

    #[stratalith_macros::stratest]
    #[case::backspace(Command::Input(InputCommand::Backspace))]
    #[case::delete(Command::Input(InputCommand::Delete))]
    fn directional_deletion_removes_the_entire_selection(#[case] command: Command) {
        let mut id = None;
        let doc = document([paragraph([text("a😀ob").capture(&mut id)])]).unwrap();
        let block = doc.blocks()[0];
        let mut editor = EditorEngine::new(
            doc,
            Selection {
                anchor: block_position(block, 3),
                focus: block_position(block, 1),
            },
        )
        .unwrap();

        editor.execute(command, editor.selection(), None).unwrap();

        assert_text(&editor, id.unwrap(), "ab");
        assert_eq!(
            editor.selection(),
            Selection::caret(block_position(block, 1))
        );
    }

    #[stratalith_macros::stratest]
    #[case::backspace(Command::Input(InputCommand::Backspace), 1, 0)]
    #[case::delete(Command::Input(InputCommand::Delete), 0, 1)]
    fn directional_deletion_joins_sibling_paragraphs_at_the_boundary(
        #[case] command: Command,
        #[case] paragraph_index: usize,
        #[case] offset: usize,
    ) {
        let mut node = None;
        let doc = document([block(
            BlockKind::BlockQuote,
            [
                paragraph([text("L").capture(&mut node)]),
                paragraph([text("R")]),
            ],
        )])
        .unwrap();
        let parent = doc.blocks()[0];
        let siblings = doc.node(parent).unwrap().children();
        let left = siblings[0];
        let at = block_position(siblings[paragraph_index], offset);
        let mut editor = editor_at(doc, at);

        editor.execute(command, editor.selection(), None).unwrap();

        assert_eq!(editor.document.node(parent).unwrap().children(), &[left]);
        assert_text(&editor, node.unwrap(), "LR");
        assert_eq!(
            editor.selection(),
            Selection::caret(block_position(left, 1))
        );
    }

    #[test]
    fn enter_replaces_the_selection_and_redo_restores_the_split_ids() {
        let mut id = None;
        let doc = document([paragraph([text("abcd").capture(&mut id)])]).unwrap();
        let left = doc.blocks()[0];
        let selection = Selection {
            anchor: block_position(left, 1),
            focus: block_position(left, 3),
        };
        let mut editor = EditorEngine::new(doc, selection).unwrap();
        editor
            .execute(
                Command::Input(InputCommand::Enter),
                editor.selection(),
                None,
            )
            .unwrap();
        let right = editor.document.blocks()[1];
        let suffix = editor.document.node(right).unwrap().children()[0];

        editor
            .execute(
                Command::History(HistoryCommand::Undo),
                editor.selection(),
                None,
            )
            .unwrap();
        assert_text(&editor, id.unwrap(), "abcd");
        assert_eq!(editor.selection(), selection);

        editor
            .execute(
                Command::History(HistoryCommand::Redo),
                editor.selection(),
                None,
            )
            .unwrap();
        assert_eq!(editor.document.blocks(), &[left, right]);
        assert_text(&editor, id.unwrap(), "a");
        assert_text(&editor, suffix, "d");
        assert_eq!(
            editor.selection(),
            Selection::caret(block_position(right, 0))
        );
    }

    #[test]
    fn a_new_edit_after_undo_discards_redo_without_reusing_abandoned_ids() {
        let doc = document([paragraph([])]).unwrap();
        let at = block_position(doc.blocks()[0], 0);
        let mut editor = editor_at(doc, at);
        editor
            .execute(
                Command::Input(InputCommand::Enter),
                editor.selection(),
                None,
            )
            .unwrap();
        let abandoned = editor.selection().focus;
        editor
            .execute(
                Command::History(HistoryCommand::Undo),
                editor.selection(),
                None,
            )
            .unwrap();

        editor
            .execute(
                Command::Input(InputCommand::Enter),
                editor.selection(),
                None,
            )
            .unwrap();
        let stale = editor.set_selection(Selection::caret(abandoned));
        let redone = editor
            .execute(
                Command::History(HistoryCommand::Redo),
                editor.selection(),
                None,
            )
            .unwrap();

        assert!(matches!(stale, Err(PositionError::NodeNotFound(id)) if id == abandoned.block));
        assert!(!redone);
        assert_ne!(editor.selection().focus.block, abandoned.block);
    }

    #[stratalith_macros::stratest]
    #[case::backspace_at_document_start(Command::Input(InputCommand::Backspace))]
    #[case::delete_at_document_end(Command::Input(InputCommand::Delete))]
    #[case::empty_insertion(Command::Input(InputCommand::InsertText(String::new())))]
    fn no_op_preserves_redo(#[case] command: Command) {
        let doc = document([paragraph([])]).unwrap();
        let at = block_position(doc.blocks()[0], 0);
        let mut editor = editor_at(doc, at);
        editor
            .execute(
                Command::Input(InputCommand::InsertText("x".into())),
                editor.selection(),
                None,
            )
            .unwrap();
        editor
            .execute(
                Command::History(HistoryCommand::Undo),
                editor.selection(),
                None,
            )
            .unwrap();

        let changed = editor.execute(command, editor.selection(), None).unwrap();

        assert!(!changed);
        assert_eq!(editor.document(), &document([paragraph([])]).unwrap());
        assert_eq!(editor.selection(), Selection::caret(at));

        let redone = editor
            .execute(
                Command::History(HistoryCommand::Redo),
                editor.selection(),
                None,
            )
            .unwrap();

        assert!(redone);
        assert_eq!(
            editor.document(),
            &document([paragraph([text("x")])]).unwrap()
        );
        assert_eq!(
            editor.selection(),
            Selection::caret(BlockPosition {
                offset: 1,
                affinity: Affinity::Upstream,
                ..at
            })
        );
    }

    #[test]
    fn failed_split_after_range_deletion_preserves_document_selection_and_redo() {
        let mut id = None;
        let doc = document([text_block(
            BlockKind::Heading {
                level: HeadingLevel::H1,
            },
            [text("abc").capture(&mut id)],
        )])
        .unwrap();
        let block = doc.blocks()[0];
        let selection = Selection {
            anchor: block_position(block, 0),
            focus: block_position(block, 2),
        };
        let mut editor = EditorEngine::new(doc, selection).unwrap();
        editor
            .execute(
                Command::Input(InputCommand::Delete),
                editor.selection(),
                None,
            )
            .unwrap();
        editor
            .execute(
                Command::History(HistoryCommand::Undo),
                editor.selection(),
                None,
            )
            .unwrap();

        let other_range = Selection {
            focus: block_position(block, 1),
            ..selection
        };
        let transaction = Transaction::new([
            Edit::Delete(other_range),
            Edit::SplitParagraph(other_range.anchor),
        ]);

        let split = EditStep::stage_transaction(
            editor.document(),
            transaction,
            other_range.anchor,
            Affinity::Downstream,
            None,
        );

        assert!(matches!(split, Err(EditError::ExpectedParagraph(id)) if id == block));
        assert_text(&editor, id.unwrap(), "abc");
        assert_eq!(editor.selection(), selection);
        assert!(
            editor
                .execute(
                    Command::History(HistoryCommand::Redo),
                    editor.selection(),
                    None
                )
                .unwrap()
        );
        assert_text(&editor, id.unwrap(), "c");
    }

    #[test]
    fn enter_across_paragraph_and_code_preserves_document_selection_and_redo() {
        let doc = document([
            paragraph([text("ab")]),
            block(
                BlockKind::CodeBlock {
                    language: None,
                    code: "cd".into(),
                },
                [],
            ),
        ])
        .unwrap();
        let at = block_position(doc.blocks()[0], 1);
        let range = Selection {
            anchor: at,
            focus: block_position(doc.blocks()[1], 1),
        };
        let mut editor = editor_at(doc, at);
        editor
            .execute(
                Command::Input(InputCommand::InsertText("x".into())),
                editor.selection(),
                None,
            )
            .unwrap();
        editor
            .execute(
                Command::History(HistoryCommand::Undo),
                editor.selection(),
                None,
            )
            .unwrap();
        let before = editor.document().edit_snapshot();

        let result = editor.execute(Command::Input(InputCommand::Enter), range, None);

        assert!(matches!(result, Err(EditError::IncompatibleBlockContents)));
        assert_eq!(editor.document(), &before);
        assert_eq!(editor.selection(), Selection::caret(at));
        assert!(
            editor
                .execute(
                    Command::History(HistoryCommand::Redo),
                    editor.selection(),
                    None
                )
                .unwrap()
        );
        assert_eq!(editor.selection().focus.offset, 2);
    }

    #[test]
    fn enter_inside_code_inserts_a_newline_in_the_same_block() {
        let code = BlockKind::CodeBlock {
            language: Some("rs".into()),
            code: "€😀".into(),
        };
        let doc = document([block(code, [])]).unwrap();
        let at = block_position(doc.blocks()[0], 1);
        let mut editor = editor_at(doc, at);

        editor
            .execute(
                Command::Input(InputCommand::Enter),
                editor.selection(),
                None,
            )
            .unwrap();

        assert_eq!(editor.document.blocks(), &[at.block]);
        assert_eq!(
            editor.document.node(at.block).unwrap().kind(),
            &NodeKind::Block(BlockKind::CodeBlock {
                language: Some("rs".into()),
                code: "€\n😀".into(),
            }),
        );
        assert_eq!(
            editor.selection(),
            Selection::caret(block_position(at.block, 2))
        );
    }
}
