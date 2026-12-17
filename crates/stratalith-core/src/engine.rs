mod command;
mod error;
mod snapshot;
mod view;
use crate::collaboration::tree::{MappedDocument, NodeMap, ROOT_PARAGRAPH, Replica};
#[cfg(any(feature = "sync", test))]
use crate::collaboration::{ApplyOutcome, DocumentOperation};
use crate::collaboration::{DocumentEdit, NodeEdit, OperationId};
pub use command::{Command, SelectionAction, TextMotion};
pub use error::EditorError;
use stratalith_crdt::lamport_clock::LamportClock;
use stratalith_document::kind;
use stratalith_history::HistoryCommand;
use stratalith_replica::text::TextSplice;
pub use view::{BlockSelection, EditorView, Selection, TextSelection};

use crate::{
    Affinity, BlockSpan, Document, EditError, PositionError, TextBlockPosition, Transaction,
};
use stratalith_history::UndoHistory;

use std::time::Duration;

#[cfg(any(feature = "sync", test))]
type StructureCheck<'a> = &'a dyn Fn(&Document, &Document) -> bool;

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
    document: stratalith_document::ProjectedDocument<OperationId>,
    selection: Selection,
    history: UndoHistory<EditGroup>,
    replica: Replica,
    writer: [u8; 16],
    clock: LamportClock,
    boundary: fn(&str, usize, TextMotion) -> Option<usize>,
}

impl EditorEngine {
    /// Initializes the operation log from the complete AST. An empty paragraph
    /// is the common starting point for peers importing this log.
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
    pub fn new(mut document: Document, selection: BlockSpan) -> Result<Self, PositionError> {
        selection.validate(&document)?;
        document.merge_adjacent_bullet_lists();

        let mut clock = LamportClock::default();
        let mut replica = Replica::default();
        let first = document.blocks()[0];
        let starts_with_paragraph =
            document.node(first).unwrap().kind() == &crate::NodeKind::Paragraph(kind::Paragraph);
        if starts_with_paragraph {
            replica.ids.insert(first, ROOT_PARAGRAPH);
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
                    .expect("valid initial AST");
                clock.observe(id.sequence);
            }
        }
        replica.ids = initial_node_ids;
        let document = replica.ids.project(document);
        let selection = Selection::from_positions(
            &replica,
            MappedDocument::new(&document, &replica.ids),
            selection,
        );
        Ok(Self {
            replica,
            writer: PRIVATE_WRITER,
            clock,
            boundary: command::simple_boundary,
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
        if selection != self.selection {
            self.view().validate(selection)?;
            self.selection = selection;
            self.history.close_group();
        }
        Ok(())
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
        self.apply_remote_impl(op, selection, None)
    }

    /// Validate a merged tree before publishing it. Rejection preserves the selection
    /// and operation log. Peers must agree on the same structural constraints.
    ///
    /// ```
    /// use stratalith_core::{builder,Affinity,BlockSpan,TextBlockPosition,EditorEngine,EditorError,Command};
    /// let open=|writer| -> Result<EditorEngine,Box<dyn std::error::Error>> {
    ///     let doc=builder::document([builder::paragraph([])])?;
    ///     let at=TextBlockPosition{block:doc.blocks()[0],offset:0,affinity:Affinity::Downstream};
    ///     let mut editor=EditorEngine::new(doc,BlockSpan::caret(at))?;
    ///     editor.start_sharing(writer)?;
    ///     Ok(editor)
    /// };
    /// let (mut a,mut b)=(open([1;16])?,open([2;16])?);
    /// a.execute(Command::Enter,a.selection(),None)?;
    /// let op=&a.operations()[0];
    ///
    /// let result=b.apply_remote_checked(op,b.selection(),|_,after|after.blocks().len()==1);
    ///
    /// assert!(matches!(result,Err(EditorError::InvalidStructure)));
    /// assert!(b.operations().is_empty());
    /// assert_eq!(b.document().blocks().len(),1);
    /// b.apply_remote(op)?;
    /// assert_eq!(b.document().blocks().len(),2);
    /// # Ok::<(), Box<dyn std::error::Error>>(())
    /// ```
    #[cfg(any(feature = "sync", test))]
    pub fn apply_remote_checked(
        &mut self,
        op: &DocumentOperation,
        selection: Selection,
        accepts: impl Fn(&Document, &Document) -> bool,
    ) -> Result<ApplyOutcome, EditorError> {
        self.apply_remote_impl(op, selection, Some(&accepts))
    }

    #[cfg(any(feature = "sync", test))]
    fn apply_remote_impl(
        &mut self,
        op: &DocumentOperation,
        selection: Selection,
        check: Option<StructureCheck<'_>>,
    ) -> Result<ApplyOutcome, EditorError> {
        if selection != self.selection {
            self.view().validate(selection)?;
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
        let outcome = match check {
            Some(accepts) => self
                .replica
                .apply_checked(&mut self.document, op, accepts)?,
            None => self.replica.apply(&mut self.document, op)?,
        };
        if outcome == ApplyOutcome::Applied {
            self.clock.observe(op.id.sequence);
            self.selection = selection.after_projection(&self.replica, &self.document);
            self.history.close_group();
        }
        Ok(outcome)
    }

    fn apply_history(&mut self, command: HistoryCommand) -> Result<(), EditorError> {
        self.history
            .try_apply(command, |group| {
                let undone = matches!(command, HistoryCommand::Undo);
                let id = issue_operation_id(self.writer, &mut self.clock)?;
                let op = self.replica.operation_with_current_dependencies(
                    id,
                    DocumentEdit::SetUndone {
                        targets: group.operations.clone(),
                        undone,
                    },
                );
                self.replica.apply(&mut self.document, &op)?;
                self.selection = (if undone { group.before } else { group.after })
                    .after_projection(&self.replica, &self.document);
                Ok(())
            })
            .map(|_| ())
    }

    fn commit_edit_step(
        &mut self,
        id: OperationId,
        step: EditStep,
        previous: Option<&CommandPreview>,
    ) -> Result<(CommandPreview, Selection), EditorError> {
        let before = previous.map_or_else(
            || MappedDocument::new(&self.document, &self.replica.ids),
            |preview| MappedDocument::new(&preview.document, &preview.ids),
        );
        let (op, preview_node_ids) = self.replica.prepare_local_patch(
            id,
            before,
            &step.document,
            step.splice.as_ref(),
            step.suffix,
        )?;
        self.replica.apply(&mut self.document, &op)?;
        let after = Selection::from_positions(
            &self.replica,
            MappedDocument::new(&step.document, &preview_node_ids),
            step.after,
        );
        let preview = CommandPreview {
            document: step.document,
            ids: preview_node_ids,
        };
        Ok((preview, after))
    }

    fn commit_text_splice(
        &mut self,
        before: Selection,
        node: crate::NodeId,
        splice: TextSplice,
        after: TextBlockPosition,
        typing_at: Option<Duration>,
    ) -> Result<(), EditorError> {
        let id = issue_operation_id(self.writer, &mut self.clock)?;
        let op = self.replica.prepare_local_splice(id, node, splice);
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
        typing_at: Option<Duration>,
    ) {
        if let Some(group) = self
            .history
            .open_group_mut()
            .filter(|g| g.continues_typing(before_anchors, typing_at))
        {
            group.operations.push(id);
            group.after = after;
            group.last_typing_at = typing_at;
        } else {
            self.history.record(EditGroup {
                operations: vec![id],
                before: before_anchors,
                after,
                last_typing_at: typing_at,
            });
        }
        self.selection = after;
    }
}

// The next step of a compound command was staged against this exact preview.
struct CommandPreview {
    document: Document,
    ids: NodeMap,
}

struct EditGroup {
    operations: Vec<OperationId>,
    before: Selection,
    after: Selection,
    last_typing_at: Option<Duration>,
}

const PRIVATE_WRITER: [u8; 16] = [0; 16];

fn issue_operation_id(
    writer: [u8; 16],
    clock: &mut LamportClock,
) -> Result<OperationId, EditorError> {
    Ok(OperationId {
        writer,
        sequence: clock.tick().ok_or(EditorError::ClockExhausted)?,
        operation: 0,
    })
}

impl EditGroup {
    fn continues_typing(&self, before: Selection, now: Option<Duration>) -> bool {
        self.after == before
            && now
                .zip(self.last_typing_at)
                .and_then(|(now, last)| now.checked_sub(last))
                .is_some_and(|gap| gap <= Duration::from_millis(500))
    }
}

struct EditStep {
    document: Document,
    splice: Option<(crate::NodeId, TextSplice)>,
    // Start of the preserved suffix before and after the edit.
    suffix: Option<(TextBlockPosition, TextBlockPosition)>,
    after: BlockSpan,
    typing_at: Option<Duration>,
}

impl EditStep {
    fn stage_transaction(
        document: &Document,
        transaction: Transaction,
        cursor: TextBlockPosition,
        resulting_caret_affinity: Affinity,
        typing_at: Option<Duration>,
    ) -> Result<EditStep, EditError> {
        let (document, changes) = transaction.stage(document)?;
        let mapped: TextBlockPosition = changes.get_position_after_edits(cursor.into())?.into();
        let after = BlockSpan::caret(TextBlockPosition {
            affinity: resulting_caret_affinity,
            ..mapped
        });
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
    mod collaboration;
    mod editing;
    mod selection;
    mod typing;
    mod undo;
    fn tree(document: &Document) -> Vec<(&crate::NodeKind, usize)> {
        document
            .walk()
            .map(|n| (n.kind(), n.children().len()))
            .collect()
    }

    use super::*;
    use crate::builder::{block, document, paragraph, strong, text, text_block};
    use crate::{Edit, HeadingLevel, NodeId, NodeKind};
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
    fn deep_snapshot_reopens_with_its_selection() {
        let mut doc = Document::new();
        let mut parent = None;
        let mut ids = doc.unissued_node_ids();
        let kinds = std::iter::repeat_n(NodeKind::from(kind::BlockQuote), 512)
            .chain([kind::Paragraph.into(), kind::Text("底🌱".into()).into()]);
        let edits = kinds.map(|kind| {
            let id = ids.next().unwrap();
            let edit = Edit::InsertNode {
                id,
                parent,
                index: 0,
                kind,
            };
            parent = Some(id);
            edit
        });
        Transaction::new(edits).apply(&mut doc, None).unwrap();
        let block = doc.walk().nth(512).unwrap().id();
        let editor = editor_at(doc, block_position(block, 1));
        let bytes = editor.snapshot();
        let restored = EditorEngine::from_snapshot(&bytes).unwrap();
        assert_eq!(tree(restored.document()), tree(editor.document()));
        assert_eq!(restored.view().selection_positions().focus().offset, 1);
        assert_eq!(restored.snapshot(), bytes);
        assert!(EditorEngine::from_snapshot(&bytes[..bytes.len() - 1]).is_err());
    }
}
