mod caret;
mod command;
mod edit_group;
mod error;
mod issue;
mod publication;
mod replay;
mod snapshot;
mod snapshot_header;
mod step_batch;
mod submission;
mod selection;
mod view;
use crate::collaboration::tree::{MappedDocument, ROOT_PARAGRAPH, Replica};
#[cfg(any(feature = "sync", test))]
use crate::collaboration::ApplyOutcome;
use crate::collaboration::{DocumentEdit, DocumentOperation, NodeEdit, OperationId};
pub use command::Command;
use command::text_step::EditStep;
use edit_group::EditGroup;
pub use error::EditorError;
use stratalith_crdt::lamport_clock::LamportClock;
use stratalith_document::binary::{block_at_ordinal, block_ordinal};
use stratalith_document::{ProjectedDocument, kind};
use stratalith_history::HistoryCommand;
use stratalith_replica::text::TextSplice;
pub use selection::Selection;
pub use view::EditorView;

use crate::{
    Affinity, BlockSpan, Document, EditError, PositionError, TextBlockPosition, Transaction,
};
use stratalith_history::UndoHistory;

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
/// use stratalith_core::{Affinity, TextBlockPosition, Command, EditorEngine, BlockSpan};
///
/// let doc = document([paragraph([])])?;
/// let start = TextBlockPosition { block: doc.blocks()[0], offset: 0, affinity: Affinity::Downstream };
/// let mut editor = EditorEngine::new(doc, BlockSpan::caret(start))?;
///
/// editor.execute(Command::InsertText("OK".into()), editor.selection(), None)?;
/// editor.execute(Command::Undo, editor.selection(), None)?;
/// let selection_after_undo = editor.view().selection_positions();
/// editor.execute(Command::Redo, editor.selection(), None)?;
///
/// assert_eq!(selection_after_undo, BlockSpan::caret(start));
/// assert_eq!(editor.view().selection_positions().focus().offset, 2);
/// # Ok::<(), Box<dyn std::error::Error>>(())
/// ```
pub struct EditorEngine {
    document: ProjectedDocument<OperationId>,
    selection: Selection,
    history: UndoHistory<EditGroup>,
    replica: Replica,
    writer: [u8; 16],
    clock: LamportClock,
}

impl EditorEngine {
    /// Initializes the operation log from the complete AST. An empty paragraph
    /// is the common starting point for peers importing this log.
    /// Rejects an invalid selection, an exhausted session or node ID space,
    /// or content that cannot be represented by the initial replica operation.
    ///
    /// ```
    /// use stratalith_core::{builder, Affinity, TextBlockPosition, EditorEngine, BlockSpan};
    /// let doc = builder::document([builder::paragraph([builder::text("draft")])])?;
    /// let at = TextBlockPosition { block: doc.blocks()[0], offset: 0, affinity: Affinity::Downstream };
    ///
    /// let editor = EditorEngine::new(doc, BlockSpan::caret(at))?;
    ///
    /// assert_eq!(editor.document().text_content(at.block).as_deref(), Some("draft"));
    /// # Ok::<(), Box<dyn std::error::Error>>(())
    /// ```
    pub fn new(document: Document, selection: BlockSpan) -> Result<Self, PositionError> {
        selection.validate(&document)?;

        let mut clock = LamportClock::default();
        let mut replica = Replica::try_new()?;
        let first = document.blocks()[0];
        let starts_with_paragraph =
            document.node(first).unwrap().kind() == &crate::NodeKind::Paragraph(kind::Paragraph);
        if starts_with_paragraph && !replica.ids.bind(first, ROOT_PARAGRAPH) {
            return Err(PositionError::UnrepresentableDocument);
        }
        let id = OperationId {
            sequence: 1,
            ..ROOT_PARAGRAPH
        };
        let (mut seed, initial_node_ids) = replica.prepare_local_patch(
            id,
            MappedDocument::new(&Document::new(), &replica.ids),
            &document,
            None,
            None,
        )?;
        if let DocumentEdit::Patch(edits) = &mut seed.edit {
            if starts_with_paragraph {
                edits.retain(|edit| {
                    !matches!(
                        edit,
                        NodeEdit::Kind {
                            node: ROOT_PARAGRAPH,
                            ..
                        } | NodeEdit::Place {
                            node: ROOT_PARAGRAPH,
                            ..
                        }
                    )
                });
            } else {
                edits.push(NodeEdit::Remove(ROOT_PARAGRAPH));
            }
            if !edits.is_empty() {
                replica
                    .apply_to_replica_state(&seed)
                    .map_err(|_| PositionError::UnrepresentableDocument)?;
                clock.observe(id.sequence);
            }
        }
        replica.ids = initial_node_ids;
        let document = replica.ids.project(document)?;
        let selection = Selection::from_positions(
            &replica,
            MappedDocument::new(&document, &replica.ids),
            selection,
        );
        Ok(Self {
            replica,
            writer: PRIVATE_WRITER,
            clock,
            document,
            selection,
            history: UndoHistory::default(),
        })
    }

    pub fn document(&self) -> &Document {
        &self.document
    }

    pub fn selection(&self) -> Selection {
        self.selection
    }

    pub fn view(&self) -> EditorView<'_> {
        EditorView(self)
    }

    /// Report a caret move or range change that occurs between commands. Moving
    /// away and back still breaks a typing group, even though the next command
    /// sees the original caret. Reporting the same selection leaves the group intact.
    /// Selection changes themselves create no undo entry.
    pub fn set_selection(&mut self, selection: Selection) -> Result<(), PositionError> {
        self.selection.install(self.replica.session, selection, &mut self.history)
    }

    /// Operations in delivery order, including the initial tree and selective undo.
    ///
    /// ```
    /// use stratalith_core::{builder, Affinity, TextBlockPosition, EditorEngine, BlockSpan};
    /// let doc = builder::document([builder::paragraph([])])?;
    /// let at = TextBlockPosition { block: doc.blocks()[0], offset: 0, affinity: Affinity::Downstream };
    /// let editor = EditorEngine::new(doc, BlockSpan::caret(at))?;
    ///
    /// let operations = editor.operations();
    ///
    /// assert!(operations.is_empty());
    /// # Ok::<(), Box<dyn std::error::Error>>(())
    /// ```
    #[cfg(any(feature = "sync", test))]
    pub fn operations(&self) -> &[DocumentOperation] {
        self.replica.operations()
    }

    /// Assign a unique writer before exchanging operations. One origin supplies
    /// the initial history. Joining peers open an empty paragraph.
    ///
    /// ```
    /// use stratalith_core::{builder, Affinity, TextBlockPosition, EditorEngine, BlockSpan};
    /// let doc = builder::document([builder::paragraph([])])?;
    /// let at = TextBlockPosition { block: doc.blocks()[0], offset: 0, affinity: Affinity::Downstream };
    /// let mut editor = EditorEngine::new(doc, BlockSpan::caret(at))?;
    ///
    /// editor.start_sharing([1; 16])?;
    ///
    /// assert!(editor.operations().is_empty());
    /// # Ok::<(), Box<dyn std::error::Error>>(())
    /// ```
    #[cfg(any(feature = "sync", test))]
    pub fn start_sharing(&mut self, writer: [u8; 16]) -> Result<(), EditorError> {
        if writer == PRIVATE_WRITER || (self.writer != PRIVATE_WRITER && self.writer != writer) {
            return Err(EditorError::InvalidWriter);
        }
        self.writer = writer;
        Ok(())
    }

    /// Retry a missing dependency after importing the referenced update.
    /// Remote changes leave the local undo and redo stacks intact.
    ///
    /// ```
    /// use stratalith_core::{builder, Affinity, TextBlockPosition, Command, EditorEngine, BlockSpan};
    /// use stratalith_core::collaboration::ApplyOutcome;
    /// let open = |writer| -> Result<EditorEngine, Box<dyn std::error::Error>> {
    ///     let doc = builder::document([builder::paragraph([])])?;
    ///     let at = TextBlockPosition { block: doc.blocks()[0], offset: 0, affinity: Affinity::Downstream };
    ///     let mut editor = EditorEngine::new(doc, BlockSpan::caret(at))?;
    ///     editor.start_sharing(writer)?;
    ///     Ok(editor)
    /// };
    /// let (mut alice, mut bob) = (open([1;16])?, open([2;16])?);
    /// alice.execute(Command::Enter, alice.selection(), None)?;
    ///
    /// let outcome = bob.apply_remote(&alice.operations()[0])?;
    ///
    /// assert_eq!(outcome, ApplyOutcome::Applied);
    /// assert_eq!(bob.document().blocks().len(), 2);
    /// # Ok::<(), Box<dyn std::error::Error>>(())
    /// ```
    #[cfg(any(feature = "sync", test))]
    pub fn apply_remote(&mut self, op: &DocumentOperation) -> Result<ApplyOutcome, EditorError> {
        self.apply_remote_with_selection(op, self.selection)
    }

    /// The operation identifies the nodes it edits. A newly applied operation
    /// carries the supplied host selection forward. A rejected or duplicate
    /// operation preserves the editor's previous selection.
    ///
    /// ```
    /// use stratalith_core::{builder, Affinity, TextBlockPosition, Command, EditorEngine, BlockSpan};
    /// let open = |writer| -> Result<EditorEngine, Box<dyn std::error::Error>> {
    ///     let doc = builder::document([builder::paragraph([])])?;
    ///     let at = TextBlockPosition { block: doc.blocks()[0], offset: 0, affinity: Affinity::Downstream };
    ///     let mut editor = EditorEngine::new(doc, BlockSpan::caret(at))?;
    ///     editor.start_sharing(writer)?;
    ///     Ok(editor)
    /// };
    /// let (mut alice, mut bob) = (open([1;16])?, open([2;16])?);
    /// alice.execute(Command::InsertText("abc".into()), alice.selection(), None)?;
    /// bob.apply_remote(&alice.operations()[0])?;
    /// let caret = |block, offset| BlockSpan::caret(TextBlockPosition { block, offset, affinity: Affinity::Upstream });
    /// let block = bob.document().blocks()[0];
    /// let after_a = bob.view().track_selection(caret(block, 1))?;
    /// let start = alice.view().track_selection(caret(alice.document().blocks()[0], 0))?;
    /// alice.execute(Command::InsertText("!".into()), start, None)?;
    ///
    /// bob.apply_remote_with_selection(&alice.operations()[1], after_a)?;
    ///
    /// assert_eq!(bob.document().text_content(block).as_deref(), Some("!abc"));
    /// assert_eq!(bob.view().selection_positions(), caret(block, 2));
    /// # Ok::<(), Box<dyn std::error::Error>>(())
    /// ```
    #[cfg(any(feature = "sync", test))]
    pub fn apply_remote_with_selection(
        &mut self,
        op: &DocumentOperation,
        selection: Selection,
    ) -> Result<ApplyOutcome, EditorError> {
        if selection != self.selection {
            self.view().resolve_selection(selection)?;
        }
        if self.writer == PRIVATE_WRITER
            || op.id.writer == self.writer
                && !self
                    .operations()
                    .iter()
                    .any(|existing| existing.id == op.id)
        {
            return Err(EditorError::InvalidWriter);
        }
        let outcome = self.replica.apply(&mut self.document, op)?;
        if outcome == ApplyOutcome::Applied {
            edit_group::remote_applied(
                &mut self.history,
                &mut self.selection,
                &mut self.clock,
                selection,
                op.id.sequence,
            );
        }
        Ok(outcome)
    }

    fn apply_history(&mut self, command: HistoryCommand) -> Result<(), EditorError> {
        replay::apply(
            &mut self.history,
            &mut self.selection,
            &mut self.clock,
            self.writer,
            command,
            EditorError::ClockExhausted,
            &mut self.replica,
            |operations, id, undone, replica| {
                let op = DocumentOperation::reversal(id, replica.current_dependencies(), operations, undone);
                replica.apply(&mut self.document, &op)?;
                Ok(())
            },
        )
        .map(|_| ())
    }

    fn commit_text_splice(
        &mut self,
        before: Selection,
        node: crate::NodeId,
        splice: TextSplice,
        after: TextBlockPosition,
        typing_at: Option<u128>,
    ) -> Result<(), EditorError> {
        let id = issue::next(self.writer, &self.clock).ok_or(EditorError::ClockExhausted)?;
        let op = self.replica.prepare_local_splice(id, node, splice)?;
        self.replica.apply(&mut self.document, &op)?;
        let after = Selection::from_positions(
            &self.replica,
            MappedDocument::new(&self.document, &self.replica.ids),
            BlockSpan::caret(after),
        );
        self.record_edit(id, before, after, typing_at);
        Ok(())
    }

    fn record_edit(
        &mut self,
        id: OperationId,
        before_anchors: Selection,
        after: Selection,
        typing_at: Option<u128>,
    ) {
        edit_group::record(
            &mut self.history,
            &mut self.selection,
            &mut self.clock,
            id,
            before_anchors,
            after,
            typing_at,
        );
    }
}

const PRIVATE_WRITER: [u8; 16] = [0; 16];

impl EditStep {
    fn stage_transaction(
        document: &Document,
        transaction: Transaction,
        cursor: TextBlockPosition,
        resulting_caret_affinity: Affinity,
        typing_at: Option<u128>,
    ) -> Result<EditStep, EditError> {
        let (document, changes) = transaction.stage(document)?;
        let after = caret::from_changes(&changes, cursor, resulting_caret_affinity)?;
        Ok(EditStep {
            document,
            splice: None,
            suffix: None,
            after,
            typing_at,
        })
    }
}

#[cfg(test)]
mod tests {
    fn tree(document: &Document) -> Vec<(&crate::NodeKind, usize)> {
        document
            .walk()
            .map(|n| (n.kind(), n.children().len()))
            .collect()
    }

    use super::*;
    use crate::builder::{block, document, paragraph, strong, text, text_block};
    use crate::{Edit, HeadingLevel, NodeId, NodeKind};
    use std::time::Duration;
    use stratalith_document::kind;

    mod scenarios;

    fn block_position(block: NodeId, offset: usize) -> TextBlockPosition {
        TextBlockPosition {
            block,
            offset,
            affinity: Affinity::Downstream,
        }
    }

    fn editor_at(document: Document, at: TextBlockPosition) -> EditorEngine {
        EditorEngine::new(document, BlockSpan::caret(at)).unwrap()
    }

    fn assert_text(editor: &EditorEngine, id: NodeId, value: &str) {
        assert_eq!(
            editor.document.node(id).unwrap().kind(),
            &NodeKind::Text(kind::Text(value.into()))
        );
    }

    #[test]
    fn local_and_shared_edits_use_the_same_replica_document_update() {
        let mut local = empty_editor();
        let (mut author, mut reader) = shared_pair(document([paragraph([])]).unwrap());
        let commands: [fn() -> Command; 4] = [
            || Command::InsertText("旅".into()),
            || Command::Enter,
            || Command::Undo,
            || Command::Redo,
        ];

        for (index, command) in commands.into_iter().enumerate() {
            let local_selection = local.selection();
            let shared_selection = author.selection();

            let local_operations = local.execute(command(), local_selection, None).unwrap();
            let shared_operations = author.execute(command(), shared_selection, None).unwrap();
            let outcomes: Vec<_> = shared_operations
                .iter()
                .map(|operation| reader.apply_remote(operation).unwrap())
                .collect();

            assert!(!local_operations.is_empty(), "local command {index}");
            assert!(!shared_operations.is_empty(), "shared command {index}");
            assert!(
                outcomes
                    .iter()
                    .all(|outcome| *outcome == ApplyOutcome::Applied)
            );
            for (mode, editor, operations) in [
                ("local", &local, local.operations()),
                ("shared author", &author, author.operations()),
                ("shared reader", &reader, author.operations()),
            ] {
                let committed: Vec<_> = operations.iter().map(|operation| operation.id).collect();
                assert_eq!(
                    editor.replica.document_updates, committed,
                    "{mode}, command {index}"
                );
            }
        }
    }

    fn execute_unchanged(editor: &mut EditorEngine, command: Command) -> Result<(), EditorError> {
        let state = |editor: &mut EditorEngine| {
            let targets = [HistoryCommand::Undo, HistoryCommand::Redo].map(|direction| {
                editor.history.target_group(direction).map(|group| {
                    (
                        group.operations.clone(),
                        group.before,
                        group.after,
                        group.last_typing_at,
                    )
                })
            });
            (
                editor.snapshot().unwrap(),
                editor.selection(),
                editor.operations().to_vec(),
                targets,
                editor.history.open_group_mut().is_some(),
                editor.clock.next_timestamp(),
            )
        };
        let before = state(editor);
        let result = editor
            .execute(command, editor.selection(), None)
            .map(|operations| assert!(operations.is_empty()));
        assert_eq!(state(editor), before);
        result
    }

    #[test]
    fn exhausted_clock_rejects_only_history_commands_with_a_target() {
        for undone in [false, true] {
            let mut editor = empty_editor();
            type_text(&mut editor, "猫", Some(Duration::ZERO));
            editor.clock.observe(u64::MAX - 1);
            let (pending, missing) = if undone {
                editor
                    .execute(Command::Undo, editor.selection(), None)
                    .unwrap();
                (Command::Redo, Command::Undo)
            } else {
                type_text(&mut editor, "🌱", Some(Duration::from_millis(100)));
                (Command::Undo, Command::Redo)
            };
            assert_eq!(editor.operations().last().unwrap().id.sequence, u64::MAX);
            assert_eq!(editor.clock.next_timestamp(), None);
            execute_unchanged(&mut editor, missing).unwrap();
            assert!(matches!(
                execute_unchanged(&mut editor, pending),
                Err(EditorError::ClockExhausted)
            ));
        }
    }

    #[test]
    fn rejected_history_target_can_be_retried_at_the_same_timestamp() {
        let mut editor = empty_editor();
        type_text(&mut editor, "猫", Some(Duration::ZERO));
        let next = editor.clock.next_timestamp().unwrap();
        let original = editor.operations()[0].id;
        let missing = OperationId {
            writer: [42; 16],
            ..original
        };
        editor.history.open_group_mut().unwrap().operations[0] = missing;
        assert!(matches!(
            execute_unchanged(&mut editor, Command::Undo),
            Err(EditorError::SharedOperation(
                crate::collaboration::ApplyError::MissingDependency(id)
            )) if id == missing
        ));
        editor.history.open_group_mut().unwrap().operations[0] = original;
        let undo = editor
            .execute(Command::Undo, editor.selection(), None)
            .unwrap();
        assert_eq!(undo.len(), 1);
        assert_eq!(undo[0].id.sequence, next);
        assert_eq!(editor.view().selection_positions().focus().offset, 0);
        assert!(editor.history.target_group(HistoryCommand::Redo).is_some());
    }

    #[test]
    fn exhausted_shortcut_reservation_leaves_the_last_timestamp_usable() {
        let mut control = empty_editor();
        type_text(&mut control, "# ", None);
        assert_eq!(control.operations().len(), 2);

        let mut editor = empty_editor();
        type_text(&mut editor, "a", None);
        editor
            .execute(Command::Undo, editor.selection(), None)
            .unwrap();
        editor.clock.observe(u64::MAX - 1);
        assert!(matches!(
            execute_unchanged(&mut editor, Command::InsertText("# ".into())),
            Err(EditorError::ClockExhausted)
        ));
        let write = editor
            .execute(Command::InsertText("猫".into()), editor.selection(), None)
            .unwrap();
        assert_eq!(write.len(), 1);
        assert_eq!(write[0].id.sequence, u64::MAX);
        assert_eq!(editor.view().selection_positions().focus().offset, 1);
        assert_eq!(editor.clock.next_timestamp(), None);
        assert!(editor.history.target_group(HistoryCommand::Undo).is_some());
        assert!(editor.history.target_group(HistoryCommand::Redo).is_none());
    }

    #[test]
    fn shortcut_replaces_redo_and_restores_the_literal_caret_then_the_host_range() {
        let doc = document([paragraph([]), paragraph([text("猫🌱")])]).unwrap();
        let (left, right) = (doc.blocks()[0], doc.blocks()[1]);
        let mut editor = editor_at(doc, block_position(left, 0));
        type_text(&mut editor, "枝", None);
        editor.execute(Command::Undo, editor.selection(), None).unwrap();
        assert!(editor.history.target_group(HistoryCommand::Redo).is_some());

        let start = block_position(right, 0);
        let upstream = |offset| TextBlockPosition { offset, affinity: Affinity::Upstream, ..start };
        let range = BlockSpan::new(upstream(2), start);
        let dispatch = editor.view().track_selection(range).unwrap();
        assert_ne!(dispatch, editor.selection());
        let next = editor.clock.next_timestamp().unwrap();
        let ops = editor.execute(Command::InsertText("## ".into()), dispatch, None).unwrap();
        assert_eq!(ops.len(), 2);
        let (typed, converted) = (ops[0].id, ops[1].id);
        assert_eq!((typed.sequence, converted.sequence), (next, next + 1));
        assert_eq!(ops[1].dependencies, [typed]);
        assert_eq!(editor.clock.next_timestamp(), Some(next + 2));
        assert_eq!(editor.document().node(right).unwrap().kind(),
            &NodeKind::Heading(kind::Heading { level: HeadingLevel::H2 }));
        assert_eq!(editor.view().selection_positions(), BlockSpan::caret(start));
        let heading = editor.snapshot().unwrap();
        execute_unchanged(&mut editor, Command::Redo).unwrap();

        let undo = editor.execute(Command::Undo, editor.selection(), None).unwrap();
        assert_eq!(undo[0].edit, DocumentEdit::SetUndone { targets: vec![converted], undone: true });
        assert_eq!(editor.document().text_content(right).as_deref(), Some("## "));
        assert_eq!(editor.view().selection_positions(), BlockSpan::caret(upstream(3)));
        let literal = editor.snapshot().unwrap();
        let undo = editor.execute(Command::Undo, editor.selection(), None).unwrap();
        assert_eq!(undo[0].edit, DocumentEdit::SetUndone { targets: vec![typed], undone: true });
        assert_eq!(editor.document().text_content(right).as_deref(), Some("猫🌱"));
        assert_eq!(editor.selection(), dispatch);
        assert_eq!(editor.view().selection_positions(), range);
        execute_unchanged(&mut editor, Command::Undo).unwrap();

        for expected in [literal, heading] {
            editor.execute(Command::Redo, editor.selection(), None).unwrap();
            assert_eq!(editor.snapshot().unwrap(), expected);
        }
        execute_unchanged(&mut editor, Command::Redo).unwrap();
    }

    #[test]
    fn typing_groups_use_the_gap_since_the_last_insertion() {
        let doc = document([paragraph([])]).unwrap();
        let at = block_position(doc.blocks()[0], 0);
        let mut editor = editor_at(doc, at);

        for (text, millis) in [("a", 0), ("b", 500), ("c", 1000), ("d", 1501)] {
            editor
                .execute(
                    Command::InsertText(text.into()),
                    editor.selection(),
                    Some(Duration::from_millis(millis)),
                )
                .unwrap();
        }
        editor
            .execute(Command::Undo, editor.selection(), None)
            .unwrap();

        let after_first_undo = editor.document().clone();
        let grouped_operations = editor
            .execute(Command::Undo, editor.selection(), None)
            .unwrap()
            .len();
        let remaining_operations = editor
            .execute(Command::Undo, editor.selection(), None)
            .unwrap()
            .len();

        assert_eq!(
            tree(&after_first_undo),
            tree(&document([paragraph([text("abc")])]).unwrap())
        );
        assert_eq!(grouped_operations, 1);
        assert_eq!(
            tree(editor.document()),
            tree(&document([paragraph([])]).unwrap())
        );
        assert_eq!(remaining_operations, 0);
    }

    #[test]
    fn only_an_applied_history_request_closes_typing_at_the_half_second_boundary() {
        let history = |editor: &mut EditorEngine, command| {
            editor.execute(command, editor.selection(), None).unwrap().len()
        };
        let first_time = Duration::new(20_000_000_000, 17);
        for (round_trip, gap_nanos, grouped) in [
            (false, 500_000_000, true),
            (true, 500_000_000, false),
            (false, 500_000_001, false),
        ] {
            let doc = document([paragraph([])]).unwrap();
            let start = block_position(doc.blocks()[0], 0);
            let after = |offset| BlockSpan::caret(TextBlockPosition {
                offset, affinity: Affinity::Upstream, ..start
            });
            let mut editor = editor_at(doc, start);
            type_text(&mut editor, "猫", Some(first_time));
            let leaf = editor.document().node(start.block).unwrap().children()[0];
            if round_trip {
                assert_eq!(history(&mut editor, Command::Undo), 1);
                assert_eq!(editor.view().selection_positions(), BlockSpan::caret(start));
                assert!(editor.document().node(leaf).is_none());
                assert_eq!(history(&mut editor, Command::Redo), 1);
            } else {
                assert_eq!(history(&mut editor, Command::Redo), 0);
            }
            assert_text(&editor, leaf, "猫");
            assert_eq!(editor.view().selection_positions(), after(1));

            type_text(&mut editor, "🌱", Some(first_time + Duration::from_nanos(gap_nanos)));
            assert_text(&editor, leaf, "猫🌱");
            assert_eq!(editor.view().selection_positions(), after(2));
            assert_eq!(history(&mut editor, Command::Undo), 1);
            if !grouped {
                assert_text(&editor, leaf, "猫");
                assert_eq!(editor.view().selection_positions(), after(1));
                assert_eq!(history(&mut editor, Command::Undo), 1);
            }
            assert!(editor.document().node(start.block).unwrap().children().is_empty());
            assert_eq!(editor.view().selection_positions(), BlockSpan::caret(start));
            assert_eq!(history(&mut editor, Command::Undo), 0);
        }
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
                .execute(Command::InsertText(text.into()), editor.selection(), time)
                .unwrap();
        }
        editor
            .execute(Command::Undo, editor.selection(), None)
            .unwrap();
        let after_first_undo = editor.view().selection_positions();
        editor
            .execute(Command::Undo, editor.selection(), None)
            .unwrap();

        assert_eq!(after_first_undo.focus().offset, 3);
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
        let at = TextBlockPosition {
            affinity: Affinity::Upstream,
            ..block_position(doc.blocks()[0], 1)
        };
        let mut editor = editor_at(doc, at);
        let now = Some(Duration::ZERO);
        editor
            .execute(Command::InsertText("€".into()), editor.selection(), now)
            .unwrap();
        editor.set_selection(editor.selection()).unwrap();
        editor
            .execute(Command::InsertText("😀".into()), editor.selection(), now)
            .unwrap();
        let typed = editor.view().selection_positions();

        editor
            .execute(Command::Undo, editor.selection(), None)
            .unwrap();
        let before = editor.view().selection_positions();
        let remaining_operations = editor
            .execute(Command::Undo, editor.selection(), None)
            .unwrap()
            .len();
        editor
            .execute(Command::Redo, editor.selection(), None)
            .unwrap();

        assert_eq!(remaining_operations, 0);
        assert_eq!(before, BlockSpan::caret(at));
        assert_eq!(
            typed,
            BlockSpan::caret(TextBlockPosition { offset: 3, ..at })
        );
        assert_eq!(editor.view().selection_positions(), typed);
        assert_text(&editor, bold_text.unwrap(), "a€😀");
    }

    #[test]
    fn moving_the_caret_separates_typing_groups_and_redo_restores_the_edit_caret() {
        let doc = document([paragraph([])]).unwrap();
        let at = block_position(doc.blocks()[0], 0);
        let mut editor = editor_at(doc, at);
        let now = Some(Duration::ZERO);
        editor
            .execute(Command::InsertText("a".into()), editor.selection(), now)
            .unwrap();
        let id = editor.document.node(at.block).unwrap().children()[0];
        let after_a = editor.view().selection_positions();
        editor
            .set_selection(editor.view().track_selection(BlockSpan::caret(at)).unwrap())
            .unwrap();
        editor
            .set_selection(editor.view().track_selection(after_a).unwrap())
            .unwrap();
        editor
            .execute(Command::InsertText("b".into()), editor.selection(), now)
            .unwrap();
        let typed = editor.view().selection_positions();
        editor
            .set_selection(editor.view().track_selection(BlockSpan::caret(at)).unwrap())
            .unwrap();

        editor
            .execute(Command::Undo, editor.selection(), None)
            .unwrap();
        assert_text(&editor, id, "a");
        assert_eq!(editor.view().selection_positions(), after_a);

        editor
            .execute(Command::Redo, editor.selection(), None)
            .unwrap();
        assert_text(&editor, id, "ab");
        assert_eq!(editor.view().selection_positions(), typed);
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
        let selection = BlockSpan::new(block_position(right, 2), block_position(left, 1));
        let mut editor = editor_at(doc, block_position(left, 0));

        editor
            .execute(
                Command::InsertText("😀".into()),
                editor.view().track_selection(selection).unwrap(),
                None,
            )
            .unwrap();
        assert_eq!(editor.document.blocks(), &[left]);
        assert_text(&editor, a, "a😀f");
        assert_eq!(editor.view().selection_positions().focus().offset, 2);

        editor
            .execute(Command::Undo, editor.selection(), None)
            .unwrap();
        assert_eq!(editor.document.blocks(), &[left, right]);
        assert_text(&editor, a, "abc");
        assert_text(&editor, b, "def");
        assert_eq!(editor.view().selection_positions(), selection);
    }

    #[stratalith_macros::stratest]
    #[case::backspace(Command::Backspace, "ao", 1)]
    #[case::delete(Command::Delete, "a😀", 2)]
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
            editor.view().selection_positions(),
            BlockSpan::caret(TextBlockPosition { offset, ..at })
        );
    }

    #[stratalith_macros::stratest]
    #[case::backspace(Command::Backspace)]
    #[case::delete(Command::Delete)]
    fn directional_deletion_removes_the_entire_selection(#[case] command: Command) {
        let mut id = None;
        let doc = document([paragraph([text("a😀ob").capture(&mut id)])]).unwrap();
        let block = doc.blocks()[0];
        let mut editor = EditorEngine::new(
            doc,
            BlockSpan::new(block_position(block, 3), block_position(block, 1)),
        )
        .unwrap();

        editor.execute(command, editor.selection(), None).unwrap();

        assert_text(&editor, id.unwrap(), "ab");
        assert_eq!(
            editor.view().selection_positions(),
            BlockSpan::caret(block_position(block, 1))
        );
    }

    #[stratalith_macros::stratest]
    #[case::backspace(Command::Backspace, 1, 0)]
    #[case::delete(Command::Delete, 0, 1)]
    fn directional_deletion_joins_sibling_paragraphs_at_the_boundary(
        #[case] command: Command,
        #[case] paragraph_index: usize,
        #[case] offset: usize,
    ) {
        let mut node = None;
        let doc = document([block(
            kind::BlockQuote,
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
            editor.view().selection_positions(),
            BlockSpan::caret(block_position(left, 1))
        );
    }

    #[test]
    fn enter_replaces_the_selection_and_redo_restores_the_split_ids() {
        let mut id = None;
        let doc = document([paragraph([text("abcd").capture(&mut id)])]).unwrap();
        let left = doc.blocks()[0];
        let selection = BlockSpan::new(block_position(left, 1), block_position(left, 3));
        let mut editor = EditorEngine::new(doc, selection).unwrap();
        editor
            .execute(Command::Enter, editor.selection(), None)
            .unwrap();
        let right = editor.document.blocks()[1];
        let suffix = editor.document.node(right).unwrap().children()[0];

        editor
            .execute(Command::Undo, editor.selection(), None)
            .unwrap();
        assert_text(&editor, id.unwrap(), "abcd");
        assert_eq!(editor.view().selection_positions(), selection);

        editor
            .execute(Command::Redo, editor.selection(), None)
            .unwrap();
        assert_eq!(editor.document.blocks(), &[left, right]);
        assert_text(&editor, id.unwrap(), "a");
        assert_text(&editor, suffix, "d");
        assert_eq!(
            editor.view().selection_positions(),
            BlockSpan::caret(block_position(right, 0))
        );
    }

    #[test]
    fn a_new_edit_after_undo_discards_redo_without_reusing_abandoned_ids() {
        let doc = document([paragraph([])]).unwrap();
        let at = block_position(doc.blocks()[0], 0);
        let mut editor = editor_at(doc, at);
        editor
            .execute(Command::Enter, editor.selection(), None)
            .unwrap();
        let abandoned = editor.view().selection_positions().focus();
        editor
            .execute(Command::Undo, editor.selection(), None)
            .unwrap();

        editor
            .execute(Command::Enter, editor.selection(), None)
            .unwrap();
        let stale = editor.view().track_selection(BlockSpan::caret(abandoned));
        let redone = editor
            .execute(Command::Redo, editor.selection(), None)
            .unwrap();

        assert!(matches!(stale, Err(PositionError::NodeNotFound(id)) if id == abandoned.block));
        assert!(redone.is_empty());
        assert_ne!(
            editor.view().selection_positions().focus().block,
            abandoned.block
        );
    }

    #[stratalith_macros::stratest]
    #[case::backspace_at_document_start(Command::Backspace)]
    #[case::delete_at_document_end(Command::Delete)]
    #[case::empty_insertion(Command::InsertText(String::new()))]
    fn no_op_preserves_redo(#[case] command: Command) {
        let doc = document([paragraph([])]).unwrap();
        let at = block_position(doc.blocks()[0], 0);
        let mut editor = editor_at(doc, at);
        editor
            .execute(Command::InsertText("x".into()), editor.selection(), None)
            .unwrap();
        editor
            .execute(Command::Undo, editor.selection(), None)
            .unwrap();

        let committed = editor.execute(command, editor.selection(), None).unwrap();

        assert!(committed.is_empty());
        assert_eq!(
            tree(editor.document()),
            tree(&document([paragraph([])]).unwrap())
        );
        assert_eq!(editor.view().selection_positions(), BlockSpan::caret(at));

        let redone = editor
            .execute(Command::Redo, editor.selection(), None)
            .unwrap();

        assert_eq!(redone.len(), 1);
        assert_eq!(
            tree(editor.document()),
            tree(&document([paragraph([text("x")])]).unwrap())
        );
        assert_eq!(
            editor.view().selection_positions(),
            BlockSpan::caret(TextBlockPosition {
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
            kind::Heading {
                level: HeadingLevel::H1,
            },
            [text("abc").capture(&mut id)],
        )])
        .unwrap();
        let block = doc.blocks()[0];
        let selection = BlockSpan::new(block_position(block, 0), block_position(block, 2));
        let mut editor = EditorEngine::new(doc, selection).unwrap();
        editor
            .execute(Command::Delete, editor.selection(), None)
            .unwrap();
        editor
            .execute(Command::Undo, editor.selection(), None)
            .unwrap();

        let other_range = BlockSpan::new(selection.anchor(), block_position(block, 1));
        let transaction = Transaction::new([
            Edit::Delete(other_range),
            Edit::SplitParagraph(other_range.anchor()),
        ]);

        let split = EditStep::stage_transaction(
            editor.document(),
            transaction,
            other_range.anchor(),
            Affinity::Downstream,
            None,
        );

        assert!(matches!(split, Err(EditError::ExpectedParagraph(id)) if id == block));
        assert_text(&editor, id.unwrap(), "abc");
        assert_eq!(editor.view().selection_positions(), selection);
        let redone = editor
            .execute(Command::Redo, editor.selection(), None)
            .unwrap();

        assert_eq!(redone.len(), 1);
        assert_text(&editor, id.unwrap(), "c");
    }

    #[test]
    fn enter_across_paragraph_and_code_preserves_the_unselected_text() {
        let doc = document([
            paragraph([text("ab")]),
            block(
                kind::CodeBlock {
                    language: None,
                    code: "cd".into(),
                },
                [],
            ),
        ])
        .unwrap();
        let at = block_position(doc.blocks()[0], 1);
        let range = BlockSpan::new(at, block_position(doc.blocks()[1], 1));
        let mut editor = EditorEngine::new(doc, range).unwrap();
        let before = editor.document().clone();

        editor.execute(Command::Enter, editor.selection(), None).unwrap();
        let [prefix, inserted, suffix] = editor.document().blocks() else {
            panic!("expected a paragraph break before the surviving code block");
        };
        assert_eq!(editor.document().text_content(*prefix).as_deref(), Some("a"));
        assert!(matches!(
            editor.document().node(*suffix).unwrap().kind(),
            NodeKind::CodeBlock(kind::CodeBlock { code, .. }) if code == "d"
        ));
        assert_eq!(editor.view().selection_positions().focus().block, *inserted);
        let after = editor.document().clone();

        editor.execute(Command::Undo, editor.selection(), None).unwrap();
        assert_eq!(tree(editor.document()), tree(&before));
        assert_eq!(editor.view().selection_positions(), range);
        editor.execute(Command::Redo, editor.selection(), None).unwrap();
        assert_eq!(tree(editor.document()), tree(&after));
    }

    #[test]
    fn empty_typing_preserves_a_range_but_empty_replacement_deletes_it() {
        let code = kind::CodeBlock { language: None, code: "a猫😀b".into() };
        let doc = document([block(code, [])]).unwrap();
        let id = doc.blocks()[0];
        let range = BlockSpan::new(block_position(id, 3), block_position(id, 1));
        let mut editor = EditorEngine::new(doc, range).unwrap();
        let dispatch = editor.selection();
        let changes = editor.execute(Command::InsertText(String::new()), dispatch, None).unwrap();
        assert!(changes.is_empty());
        assert_eq!(editor.view().selection_positions(), range);
        assert_eq!(editor.document().text_content(id).as_deref(), Some("a猫😀b"));

        let delete = Command::ReplaceRange { target: dispatch, text: String::new() };
        editor.execute(delete, dispatch, None).unwrap();
        assert_eq!(editor.document().text_content(id).as_deref(), Some("ab"));
        assert_eq!(editor.view().selection_positions(), BlockSpan::caret(range.focus()));
        editor.execute(Command::Undo, editor.selection(), None).unwrap();
        assert_eq!(editor.document().text_content(id).as_deref(), Some("a猫😀b"));
        assert_eq!(editor.view().selection_positions(), range);
    }

    #[test]
    fn partial_code_deletion_across_chunks_keeps_the_start_affinity() {
        let prefix = "文".repeat(1023);
        let original = format!("{prefix}猫🌱終");
        let expected = format!("{prefix}終");
        for affinity in [Affinity::Upstream, Affinity::Downstream] {
            for backward in [false, true] {
                let code = kind::CodeBlock { language: Some("rs".into()), code: original.clone() };
                let doc = document([block(code, [])]).unwrap();
                let id = doc.blocks()[0];
                let start = TextBlockPosition { affinity, ..block_position(id, 1023) };
                let end = TextBlockPosition {
                    affinity: match affinity {
                        Affinity::Upstream => Affinity::Downstream,
                        Affinity::Downstream => Affinity::Upstream,
                    },
                    ..block_position(id, 1025)
                };
                let span = if backward { BlockSpan::new(end, start) } else { BlockSpan::new(start, end) };
                let mut editor = EditorEngine::new(doc, span).unwrap();
                let target = editor.selection();
                let delete = Command::ReplaceRange { target, text: String::new() };
                editor.execute(delete, target, None).unwrap();
                assert_eq!(editor.document().text_content(id).as_deref(), Some(expected.as_str()));
                assert_eq!(editor.view().selection_positions(), BlockSpan::caret(start));
                editor.execute(Command::Undo, editor.selection(), None).unwrap();
                assert_eq!(editor.document().text_content(id).as_deref(), Some(original.as_str()));
                assert_eq!(editor.view().selection_positions(), span);
                editor.execute(Command::Redo, editor.selection(), None).unwrap();
                assert_eq!(editor.document().text_content(id).as_deref(), Some(expected.as_str()));
                assert_eq!(editor.view().selection_positions(), BlockSpan::caret(start));
            }
        }
    }

    #[test]
    fn code_tail_append_and_replacement_after_undo_keep_the_caret() {
        let input = format!("{}終", "🌱文".repeat(1024));
        let appended = format!("猫{input}");
        for affinity in [Affinity::Upstream, Affinity::Downstream] {
            let code = kind::CodeBlock { language: Some("rs".into()), code: "猫".into() };
            let doc = document([block(code, [])]).unwrap();
            let id = doc.blocks()[0];
            let start = TextBlockPosition { affinity, ..block_position(id, 1) };
            let mut editor = EditorEngine::new(doc, BlockSpan::caret(start)).unwrap();
            let check = |editor: &EditorEngine, expected: &str, affinity| {
                let end = TextBlockPosition { affinity, ..block_position(id, expected.chars().count()) };
                assert_eq!(editor.document().text_content(id).as_deref(), Some(expected));
                assert_eq!(editor.view().selection_positions(), BlockSpan::caret(end));
            };
            let target = editor.selection();
            editor.execute(Command::ReplaceRange { target, text: input.clone() }, target, None).unwrap();
            check(&editor, &appended, Affinity::Upstream);
            editor.execute(Command::Undo, editor.selection(), None).unwrap();
            check(&editor, "猫", affinity);
            editor.execute(Command::Redo, editor.selection(), None).unwrap();
            check(&editor, &appended, Affinity::Upstream);
            editor.execute(Command::Undo, editor.selection(), None).unwrap();

            // The hidden insertion follows the visible end in tree order.
            editor.execute(Command::InsertText("別".into()), editor.selection(), None).unwrap();
            check(&editor, "猫別", Affinity::Upstream);
            editor.execute(Command::Undo, editor.selection(), None).unwrap();
            check(&editor, "猫", affinity);
        }
    }

    #[test]
    fn code_replacement_tracks_direction_and_affinity_through_undo() {
        for (a, b, expected) in [(3, 1, "a界b"), (1, 3, "a界b"), (1, 1, "a界猫😀b")] {
            for affinity in [Affinity::Upstream, Affinity::Downstream] {
                let code = kind::CodeBlock {
                    language: Some("rs".into()),
                    code: "a猫😀b".into(),
                };
                let doc = document([block(code, [])]).unwrap();
                let id = doc.blocks()[0];
                let anchor = TextBlockPosition {
                    affinity: match affinity {
                        Affinity::Upstream => Affinity::Downstream,
                        Affinity::Downstream => Affinity::Upstream,
                    },
                    ..block_position(id, a)
                };
                let focus = TextBlockPosition { affinity, ..block_position(id, b) };
                let range = BlockSpan::new(anchor, focus);
                let mut editor = EditorEngine::new(doc, range).unwrap();
                editor.execute(Command::InsertText("界".into()), editor.selection(), None).unwrap();
                assert_eq!(editor.document().text_content(id).as_deref(), Some(expected));
                let after = editor.view().selection_positions();
                assert_eq!(after.focus().offset, 2);
                assert_eq!(after.focus().affinity, Affinity::Upstream);
                assert_eq!(after.anchor(), after.focus());
                editor.execute(Command::Undo, editor.selection(), None).unwrap();
                assert_eq!(editor.document().text_content(id).as_deref(), Some("a猫😀b"));
                assert_eq!(editor.view().selection_positions(), range);
                editor.execute(Command::Redo, editor.selection(), None).unwrap();
                assert_eq!(editor.document().text_content(id).as_deref(), Some(expected));
                assert_eq!(editor.view().selection_positions(), after);
            }
        }
    }

    #[test]
    fn enter_inside_code_inserts_a_newline_in_the_same_block() {
        let code = kind::CodeBlock {
            language: Some("rs".into()),
            code: "€😀".into(),
        };
        let doc = document([block(code, [])]).unwrap();
        let at = block_position(doc.blocks()[0], 1);
        let mut editor = editor_at(doc, at);

        editor
            .execute(Command::Enter, editor.selection(), None)
            .unwrap();

        assert_eq!(editor.document.blocks(), &[at.block]);
        assert_eq!(
            editor.document.node(at.block).unwrap().kind(),
            &NodeKind::CodeBlock(kind::CodeBlock {
                language: Some("rs".into()),
                code: "€\n😀".into(),
            }),
        );
        assert_eq!(
            editor.view().selection_positions(),
            BlockSpan::caret(block_position(at.block, 2))
        );
    }

    pub(super) fn empty_editor() -> EditorEngine {
        let doc = document([paragraph([])]).unwrap();
        let at = TextBlockPosition {
            block: doc.blocks()[0],
            offset: 0,
            affinity: Affinity::Downstream,
        };
        EditorEngine::new(doc, BlockSpan::caret(at)).unwrap()
    }

    fn type_text(editor: &mut EditorEngine, text: &str, time: Option<Duration>) {
        editor
            .execute(Command::InsertText(text.into()), editor.selection(), time)
            .unwrap();
    }

    fn receive(peer: &mut EditorEngine, source: &EditorEngine) {
        for op in source.operations() {
            let wire = DocumentOperation::from_bytes(&op.to_bytes()).unwrap();
            peer.apply_remote(&wire).unwrap();
        }
    }

    #[test]
    fn enter_in_a_list_tracks_the_new_paragraph_across_different_preview_and_live_ids() {
        let mut original = None;
        let list = kind::List {
            kind: crate::ListKind::Bullet,
            tight: true,
        };
        let doc = document([block(
            list,
            [block(
                kind::ListItem,
                [paragraph([text("abcd")]).capture(&mut original)],
            )],
        )])
        .unwrap();
        let at = block_position(original.unwrap(), 2);
        let mut editor = editor_at(doc, at);
        // The command allocates the new paragraph before its list item.
        // The shared tree places the new item first, then its paragraph.
        let (_, changes) = Transaction::new([Edit::SplitBlock {
            at,
            placement: stratalith_document::SplitPlacement::NewListItem,
        }])
        .stage(editor.document())
        .unwrap();
        let preview_caret = changes.map_selection(BlockSpan::caret(at)).unwrap().focus();

        editor
            .execute(Command::Enter, editor.selection(), None)
            .unwrap();
        let committed = editor.view().selection_positions().focus();
        type_text(&mut editor, "X", None);

        assert_ne!(preview_caret.block, committed.block);
        assert_eq!(committed.offset, 0);
        assert_eq!(
            editor.document().text_content(committed.block).as_deref(),
            Some("Xcd")
        );
        assert_eq!(
            editor.document().text_content(at.block).as_deref(),
            Some("ab")
        );
    }

    #[test]
    fn remote_redo_restores_the_receivers_local_block_id() {
        let mut author = empty_editor();
        let mut peer = empty_editor();
        author.start_sharing([1; 16]).unwrap();
        peer.start_sharing([2; 16]).unwrap();
        author
            .execute(Command::Enter, author.selection(), None)
            .unwrap();
        receive(&mut peer, &author);
        let right = peer.document.blocks()[1];
        author
            .execute(Command::Undo, author.selection(), None)
            .unwrap();
        receive(&mut peer, &author);

        author
            .execute(Command::Redo, author.selection(), None)
            .unwrap();
        receive(&mut peer, &author);

        assert_eq!(peer.document.blocks()[1], right);
    }

    #[test]
    fn remote_redo_restores_the_first_leaf_without_replacing_intervening_input() {
        let (mut author, mut peer) = shared_pair(document([paragraph([])]).unwrap());
        type_text(&mut author, "猫", None);
        receive(&mut peer, &author);
        let root = peer.document().blocks()[0];
        let first = peer.document().node(root).unwrap().children()[0];
        author.execute(Command::Undo, author.selection(), None).unwrap();
        receive(&mut peer, &author);
        assert!(peer.document().node(first).is_none());

        type_text(&mut peer, "犬", None);
        let local = peer.document().node(root).unwrap().children()[0];
        assert_ne!(local, first);
        assert!(peer.document().node(first).is_none());

        author.execute(Command::Redo, author.selection(), None).unwrap();
        receive(&mut peer, &author);
        assert_text(&peer, first, "猫");
        assert_text(&peer, local, "犬");
        assert_eq!(peer.document().node(root).unwrap().children().len(), 2);
    }

    #[test]
    fn receiving_the_first_leaf_while_its_parent_is_hidden_reserves_its_identity() {
        let (mut author, mut peer) = shared_pair(document([paragraph([])]).unwrap());
        type_text(&mut author, "猫", None);
        let root = author.document().blocks()[0];
        let original = author.document().node(root).unwrap().children()[0];
        author.execute(Command::Undo, author.selection(), None).unwrap();

        // The peer never sees the first leaf. Both updates arrive while
        // the original paragraph is hidden by the pasted heading.
        let target = peer.selection();
        let paragraph = peer.document().blocks()[0];
        let heading = kind::Heading { level: HeadingLevel::H1 };
        let fragment = document([text_block(heading, [text("Title")])]).unwrap();
        peer.execute(Command::Paste { target, fragment }, target, None).unwrap();
        receive(&mut peer, &author);
        assert!(peer.document().node(paragraph).is_none());
        peer.execute(Command::Undo, peer.selection(), None).unwrap();
        assert!(peer.document().node(paragraph).unwrap().children().is_empty());

        type_text(&mut peer, "犬", None);
        receive(&mut author, &peer);
        assert!(author.document().node(original).is_none());
        let other = author.document().node(root).unwrap().children()[0];
        assert_text(&author, other, "犬");

        author.execute(Command::Redo, author.selection(), None).unwrap();
        receive(&mut peer, &author);
        assert_text(&author, original, "猫");
        assert_text(&author, other, "犬");
        assert_eq!(tree(author.document()), tree(peer.document()));
    }

    #[test]
    fn concurrent_first_insertions_share_one_leaf() {
        let (mut alice, mut bob) = shared_pair(document([paragraph([])]).unwrap());
        type_text(&mut alice, "猫", None);
        type_text(&mut bob, "犬", None);
        receive(&mut alice, &bob);
        receive(&mut bob, &alice);

        assert_eq!(tree(alice.document()), tree(bob.document()));
        let doc = alice.document();
        let [leaf] = doc.node(doc.blocks()[0]).unwrap().children() else {
            panic!("concurrent initial text belongs to a single leaf");
        };
        assert!(matches!(doc.text_content(*leaf).as_deref(), Some("犬猫" | "猫犬")));
    }

    #[test]
    fn undo_after_sharing_keeps_peer_append_and_redo_restores_original_text() {
        let mut alice = empty_editor();
        type_text(&mut alice, "猫", Some(Duration::ZERO));
        type_text(&mut alice, "🌱", Some(Duration::from_millis(100)));
        alice.start_sharing([1; 16]).unwrap();
        let mut bob = empty_editor();
        bob.start_sharing([2; 16]).unwrap();
        receive(&mut bob, &alice);
        type_text(&mut bob, "!", None);
        receive(&mut alice, &bob);

        alice
            .execute(Command::Undo, alice.selection(), None)
            .unwrap();
        receive(&mut bob, &alice);

        assert_eq!(
            tree(alice.document()),
            tree(&document([paragraph([text("!")])]).unwrap())
        );
        assert_eq!(tree(alice.document()), tree(bob.document()));

        alice
            .execute(Command::Redo, alice.selection(), None)
            .unwrap();
        receive(&mut bob, &alice);

        assert_eq!(
            tree(alice.document()),
            tree(&document([paragraph([text("猫🌱!")])]).unwrap())
        );
        assert_eq!(tree(alice.document()), tree(bob.document()));
    }

    #[test]
    fn concurrent_heading_conversion_and_rich_text_edit_survive_exchange_and_undo() {
        let doc = document([paragraph([text("#")]), paragraph([strong([text("猫")])])]).unwrap();
        let at = block_position(doc.blocks()[0], 1);
        let mut alice = editor_at(doc, at);
        alice.start_sharing([1; 16]).unwrap();
        let mut bob = empty_editor();
        bob.start_sharing([2; 16]).unwrap();
        receive(&mut bob, &alice);
        let bold = bob.document().blocks()[1];
        bob.set_selection(
            bob.view()
                .track_selection(BlockSpan::caret(TextBlockPosition {
                    affinity: Affinity::Upstream,
                    ..block_position(bold, 1)
                }))
                .unwrap(),
        )
        .unwrap();

        type_text(&mut alice, " ", None);
        type_text(&mut bob, "犬", None);
        receive(&mut alice, &bob);
        receive(&mut bob, &alice);

        assert_eq!(tree(alice.document()), tree(bob.document()));
        assert_eq!(
            bob.document()
                .node(bob.document().blocks()[0])
                .unwrap()
                .kind(),
            &NodeKind::Heading(kind::Heading {
                level: HeadingLevel::H1
            })
        );
        let strong = bob.document().node(bold).unwrap().children()[0];
        assert_text(
            &bob,
            bob.document().node(strong).unwrap().children()[0],
            "猫犬",
        );

        alice
            .execute(Command::Undo, alice.selection(), None)
            .unwrap();
        receive(&mut bob, &alice);

        assert_eq!(tree(alice.document()), tree(bob.document()));
        assert_eq!(
            bob.document()
                .node(bob.document().blocks()[0])
                .unwrap()
                .kind(),
            &NodeKind::Paragraph(kind::Paragraph)
        );
        assert_text(
            &bob,
            bob.document().node(strong).unwrap().children()[0],
            "猫犬",
        );
    }

    #[test]
    fn split_after_missing_seed_can_be_retried_and_replayed() {
        let mut alice = empty_editor();
        alice.start_sharing([1; 16]).unwrap();
        type_text(&mut alice, "ab", None);
        let middle = BlockSpan::caret(block_position(alice.document.blocks()[0], 1));
        alice
            .execute(
                Command::Enter,
                alice.view().track_selection(middle).unwrap(),
                None,
            )
            .unwrap();
        let mut bob = empty_editor();
        bob.start_sharing([2; 16]).unwrap();
        let split = &alice.operations()[1];

        let premature = bob.apply_remote(split);
        receive(&mut bob, &alice);
        let duplicate = bob.apply_remote(split).unwrap();

        assert!(matches!(
            premature,
            Err(EditorError::SharedOperation(
                crate::collaboration::ApplyError::MissingDependency(_)
            ))
        ));
        assert_eq!(duplicate, ApplyOutcome::Duplicate);
        assert_eq!(tree(alice.document()), tree(bob.document()));
        assert_eq!(bob.document().blocks().len(), 2);
    }
    #[test]
    fn concurrent_sibling_insertions_remain_separate_after_selective_undo() {
        let mut alice = empty_editor();
        let mut bob = empty_editor();
        alice.start_sharing([1; 16]).unwrap();
        bob.start_sharing([2; 16]).unwrap();
        alice
            .execute(Command::Enter, alice.selection(), None)
            .unwrap();
        bob.execute(Command::Enter, bob.selection(), None).unwrap();
        type_text(&mut alice, "A", None);
        type_text(&mut bob, "B", None);

        receive(&mut alice, &bob);
        receive(&mut bob, &alice);

        assert_eq!(tree(alice.document()), tree(bob.document()));
        assert_eq!(alice.document().blocks().len(), 3);

        alice
            .execute(Command::Undo, alice.selection(), None)
            .unwrap();
        alice
            .execute(Command::Undo, alice.selection(), None)
            .unwrap();
        receive(&mut bob, &alice);

        assert_eq!(tree(alice.document()), tree(bob.document()));
        assert_eq!(
            tree(bob.document()),
            tree(&document([paragraph([]), paragraph([text("B")])]).unwrap())
        );
    }

    #[test]
    fn rich_text_deletion_at_a_repeated_scalar_preserves_the_concurrent_insertion_site() {
        let doc = document([text_block(
            kind::Heading {
                level: HeadingLevel::H2,
            },
            [text("aaa")],
        )])
        .unwrap();
        let at = block_position(doc.blocks()[0], 0);
        let mut alice = editor_at(doc, at);
        let mut bob = empty_editor();
        alice.start_sharing([1; 16]).unwrap();
        bob.start_sharing([2; 16]).unwrap();
        receive(&mut bob, &alice);
        let right = block_position(bob.document().blocks()[0], 2);
        bob.set_selection(bob.view().track_selection(BlockSpan::caret(right)).unwrap())
            .unwrap();

        alice
            .execute(Command::Delete, alice.selection(), None)
            .unwrap();
        type_text(&mut bob, "猫", None);
        receive(&mut alice, &bob);
        receive(&mut bob, &alice);

        assert_eq!(tree(alice.document()), tree(bob.document()));
        let heading = bob.document().blocks()[0];
        assert_text(
            &bob,
            bob.document().node(heading).unwrap().children()[0],
            "a猫a",
        );
    }
    fn shared_pair(doc: Document) -> (EditorEngine, EditorEngine) {
        let start = block_position(doc.blocks()[0], 0);
        let mut alice = editor_at(doc, start);
        let mut bob = empty_editor();
        alice.start_sharing([1; 16]).unwrap();
        bob.start_sharing([2; 16]).unwrap();
        receive(&mut bob, &alice);
        (alice, bob)
    }

    #[test]
    fn saved_command_target_resolves_in_the_paragraph_created_by_a_peer() {
        let (mut alice, mut bob) = shared_pair(document([paragraph([text("abcd")])]).unwrap());
        let left = bob.document().blocks()[0];
        let saved = bob
            .view()
            .track_selection(BlockSpan::new(
                block_position(left, 4),
                block_position(left, 3),
            ))
            .unwrap();
        let before = bob.view().resolve_selection(saved).unwrap().focus();
        let command = Command::ReplaceRange {
            target: saved,
            text: "X".into(),
        };
        let split = alice
            .view()
            .track_selection(BlockSpan::caret(block_position(
                alice.document().blocks()[0],
                2,
            )))
            .unwrap();

        alice.execute(Command::Enter, split, None).unwrap();
        receive(&mut bob, &alice);
        let right = bob.document().blocks()[1];
        let view = bob.view();
        let span = view.resolve_selection(saved).unwrap();
        let [start, end] = span.ordered_endpoints(bob.document()).unwrap();
        let fragment = bob.document().extract(span).unwrap();
        let focus = span.focus();
        bob.execute(command, bob.selection(), None).unwrap();

        assert_eq!(before, block_position(left, 3));
        assert_eq!(
            (start, end),
            (block_position(right, 1), block_position(right, 2))
        );
        assert_eq!(focus, start);
        assert_eq!(
            fragment.text_content(fragment.blocks()[0]).as_deref(),
            Some("d")
        );
        assert_eq!(
            tree(bob.document()),
            tree(&document([paragraph([text("ab")]), paragraph([text("cX")])]).unwrap())
        );
    }

    #[test]
    fn typing_at_a_remote_caret_follows_its_character_into_the_split_paragraph() {
        let (mut alice, mut bob) = shared_pair(document([paragraph([text("abcd")])]).unwrap());
        let caret = BlockSpan::caret(block_position(bob.document().blocks()[0], 3));
        bob.set_selection(bob.view().track_selection(caret).unwrap())
            .unwrap();
        let cut = BlockSpan::caret(block_position(alice.document().blocks()[0], 2));

        alice
            .execute(
                Command::Enter,
                alice.view().track_selection(cut).unwrap(),
                None,
            )
            .unwrap();
        receive(&mut bob, &alice);
        type_text(&mut bob, "X", None);
        receive(&mut alice, &bob);

        assert_eq!(
            tree(bob.document()),
            tree(&document([paragraph([text("ab")]), paragraph([text("cXd")])]).unwrap())
        );
        assert_eq!(tree(alice.document()), tree(bob.document()));
    }

    #[test]
    fn backward_selection_follows_a_remote_split_and_its_undo_and_redo() {
        let (mut alice, mut bob) =
            shared_pair(document([paragraph([strong([text("猫🐈🐈犬")])])]).unwrap());
        let left = bob.document().blocks()[0];
        let before = BlockSpan::new(
            TextBlockPosition {
                affinity: Affinity::Upstream,
                ..block_position(left, 3)
            },
            block_position(left, 1),
        );
        bob.set_selection(bob.view().track_selection(before).unwrap())
            .unwrap();
        let cut = BlockSpan::caret(block_position(alice.document().blocks()[0], 2));

        alice
            .execute(
                Command::Enter,
                alice.view().track_selection(cut).unwrap(),
                None,
            )
            .unwrap();
        receive(&mut bob, &alice);
        let split = bob.view().selection_positions();
        let split_block = bob.document().blocks()[1];
        alice
            .execute(Command::Undo, alice.selection(), None)
            .unwrap();
        receive(&mut bob, &alice);
        let restored = bob.view().selection_positions();
        alice
            .execute(Command::Redo, alice.selection(), None)
            .unwrap();
        receive(&mut bob, &alice);

        assert_eq!(
            split,
            BlockSpan::new(
                TextBlockPosition {
                    block: split_block,
                    offset: 1,
                    ..before.anchor()
                },
                before.focus()
            )
        );
        assert_eq!(restored, before);
        assert_eq!(
            bob.view().selection_positions(),
            BlockSpan::new(
                TextBlockPosition {
                    block: bob.document().blocks()[1],
                    offset: 1,
                    ..before.anchor()
                },
                before.focus()
            )
        );
    }

    #[test]
    fn caret_set_on_the_split_copy_follows_undo_to_the_original_character() {
        let (mut alice, mut bob) = shared_pair(document([paragraph([text("abcd")])]).unwrap());
        let cut = BlockSpan::caret(block_position(alice.document().blocks()[0], 2));
        alice
            .execute(
                Command::Enter,
                alice.view().track_selection(cut).unwrap(),
                None,
            )
            .unwrap();
        receive(&mut bob, &alice);
        bob.set_selection(
            bob.view()
                .track_selection(BlockSpan::caret(block_position(
                    bob.document().blocks()[1],
                    1,
                )))
                .unwrap(),
        )
        .unwrap();

        alice
            .execute(Command::Undo, alice.selection(), None)
            .unwrap();
        receive(&mut bob, &alice);

        assert_eq!(
            bob.view().selection_positions(),
            BlockSpan::caret(block_position(bob.document().blocks()[0], 3))
        );
    }

    #[test]
    fn join_maps_the_start_of_a_removed_leaf_to_the_join_boundary() {
        let (mut alice, mut bob) =
            shared_pair(document([paragraph([text("aa")]), paragraph([text("aa")])]).unwrap());
        let right = TextBlockPosition {
            affinity: Affinity::Upstream,
            ..block_position(bob.document().blocks()[1], 0)
        };
        bob.set_selection(bob.view().track_selection(BlockSpan::caret(right)).unwrap())
            .unwrap();
        let end = BlockSpan::caret(block_position(alice.document().blocks()[0], 2));

        alice
            .execute(
                Command::Delete,
                alice.view().track_selection(end).unwrap(),
                None,
            )
            .unwrap();
        receive(&mut bob, &alice);

        assert_eq!(
            bob.view().selection_positions(),
            BlockSpan::caret(TextBlockPosition {
                block: bob.document().blocks()[0],
                offset: 2,
                ..right
            })
        );
    }
    #[test]
    fn join_of_equal_text_tracks_the_surviving_copy_across_a_replaced_range() {
        let (mut alice, mut bob) =
            shared_pair(document([paragraph([text("aaaa")]), paragraph([text("aa")])]).unwrap());
        bob.set_selection(
            bob.view()
                .track_selection(BlockSpan::caret(block_position(
                    bob.document().blocks()[1],
                    1,
                )))
                .unwrap(),
        )
        .unwrap();
        let target = BlockSpan::new(
            block_position(alice.document().blocks()[0], 2),
            block_position(alice.document().blocks()[1], 0),
        );

        alice
            .execute(
                Command::Delete,
                alice.view().track_selection(target).unwrap(),
                None,
            )
            .unwrap();
        receive(&mut bob, &alice);

        assert_eq!(
            tree(bob.document()),
            tree(&document([paragraph([text("aaaa")])]).unwrap())
        );
        assert_eq!(
            bob.view().selection_positions(),
            BlockSpan::caret(block_position(bob.document().blocks()[0], 3))
        );
    }

    #[test]
    fn undo_restores_the_saved_character_after_a_peer_split() {
        let (mut alice, mut bob) =
            shared_pair(document([paragraph([text("abcd")]), paragraph([])]).unwrap());
        let before = BlockSpan::caret(block_position(bob.document().blocks()[0], 3));
        let target = BlockSpan::caret(block_position(bob.document().blocks()[1], 0));
        bob.execute(
            Command::ReplaceRange {
                target: bob.view().track_selection(target).unwrap(),
                text: "X".into(),
            },
            bob.view().track_selection(before).unwrap(),
            None,
        )
        .unwrap();
        receive(&mut alice, &bob);
        let cut = BlockSpan::caret(block_position(alice.document().blocks()[0], 2));
        alice
            .execute(
                Command::Enter,
                alice.view().track_selection(cut).unwrap(),
                None,
            )
            .unwrap();
        receive(&mut bob, &alice);

        bob.execute(Command::Undo, bob.selection(), None).unwrap();

        assert_eq!(
            tree(bob.document()),
            tree(
                &document([
                    paragraph([text("ab")]),
                    paragraph([text("cd")]),
                    paragraph([])
                ])
                .unwrap()
            )
        );
        assert_eq!(
            bob.view().selection_positions(),
            BlockSpan::caret(block_position(bob.document().blocks()[1], 1))
        );
    }

    #[test]
    fn hard_break_boundary_moves_with_the_inline_node() {
        use crate::builder::inline;
        let (mut alice, mut bob) = shared_pair(
            document([paragraph([
                text("ab"),
                inline(kind::HardBreak, []),
                text("cd"),
            ])])
            .unwrap(),
        );
        bob.set_selection(
            bob.view()
                .track_selection(BlockSpan::caret(block_position(
                    bob.document().blocks()[0],
                    2,
                )))
                .unwrap(),
        )
        .unwrap();
        let cut = BlockSpan::caret(block_position(alice.document().blocks()[0], 1));

        alice
            .execute(
                Command::Enter,
                alice.view().track_selection(cut).unwrap(),
                None,
            )
            .unwrap();
        receive(&mut bob, &alice);

        assert_eq!(
            bob.view().selection_positions(),
            BlockSpan::caret(block_position(bob.document().blocks()[1], 1))
        );
    }

    #[test]
    fn empty_paragraph_boundaries_keep_both_affinities_as_text_arrives() {
        let (mut alice, mut bob) = shared_pair(document([paragraph([])]).unwrap());
        let start = block_position(bob.document().blocks()[0], 0);
        let before = TextBlockPosition {
            affinity: Affinity::Upstream,
            ..start
        };
        bob.set_selection(
            bob.view()
                .track_selection(BlockSpan::new(start, before))
                .unwrap(),
        )
        .unwrap();

        type_text(&mut alice, "🌱", None);
        receive(&mut bob, &alice);

        assert_eq!(
            bob.view().selection_positions(),
            BlockSpan::new(TextBlockPosition { offset: 1, ..start }, before)
        );
    }
}
