mod command;
mod error;
mod history;
mod snapshot;
mod view;
#[cfg(any(feature = "collaboration", test))]
use crate::collaboration::{ApplyOutcome, DocumentOperation};
use crate::collaboration::{MappedDocument, NodeMap, Replica};
pub use command::{Command, SelectionAction, TextMotion, is_web_url};
use deltalith_crdt::LamportClock;
use deltalith_replica::text::{OperationId, TextSplice};
pub use error::EditorError;
use history::HistoryCommand;
pub use snapshot::CheckpointReader;
use snapshot::pages::HistoryPages;
pub use view::{BlockSelection, EditorView, Selection, TextSelection};

use crate::{
    Affinity, BlockSpan, Document, EditError, PositionError, TextBlockPosition, Transaction,
};

use std::time::Duration;

#[cfg(any(feature = "collaboration", test))]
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
    history: HistoryPages,
    // Only the suffix after this checkpoint needs per-operation annotations.
    checkpoint_len: usize,
    // Local annotations never travel with a replicated operation.
    journal: std::collections::BTreeMap<OperationId, snapshot::LocalEdit>,
    pub(crate) replica: Replica,
    pub(crate) writer: [u8; 16],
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
        let writer = fresh_writer();
        let replica = Replica::from_document(&document, &mut clock, writer)?;
        let document = replica.ids.project(document);
        let selection = Selection::from_positions(
            &replica,
            MappedDocument::new(&document, &replica.ids),
            selection,
        );
        Ok(Self {
            replica,
            writer,
            clock,
            boundary: command::simple_boundary,
            document,
            selection,
            history: HistoryPages::default(),
            checkpoint_len: 0,
            journal: Default::default(),
        })
    }

    /// Apply a schema migration without adding an undo entry or clearing redo.
    ///
    /// ```
    /// use stratalith_core::{builder, Affinity, BlockSpan, EditorEngine, HeadingLevel, TextBlockPosition};
    /// use stratalith_document::{Edit, Transaction};
    /// let doc = builder::document([builder::paragraph([])])?;
    /// let block = doc.blocks()[0];
    /// let at = TextBlockPosition { block, offset: 0, affinity: Affinity::Downstream };
    /// let mut editor = EditorEngine::new(doc, BlockSpan::caret(at))?;
    /// let migration = Transaction::new([Edit::SetHeading { block, level: HeadingLevel::H1 }]);
    ///
    /// editor.migrate(migration)?;
    ///
    /// assert_eq!(editor.operation_count(), 1);
    /// # Ok::<(), Box<dyn std::error::Error>>(())
    /// ```
    pub fn migrate(&mut self, transaction: Transaction) -> Result<(), EditorError> {
        let (after, _) = transaction.stage(&self.document)?;
        let before = MappedDocument::new(&self.document, &self.replica.ids);
        let id = issue_operation_id(self.writer, &mut self.clock)?;
        let (operation, _) = self
            .replica
            .prepare_local_patch(id, before, &after, None, None)?;
        self.replica.apply(&mut self.document, &operation)?;
        self.selection = self
            .selection
            .after_projection(&self.replica, &self.document);
        self.history.close_group();
        Ok(())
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
    #[cfg(any(feature = "collaboration", test))]
    pub fn operations(&self) -> &[DocumentOperation] {
        self.replica.operations()
    }

    /// Number of committed operations without expanding archived pages.
    ///
    /// ```
    /// use stratalith_core::{builder::*,Affinity,BlockSpan,TextBlockPosition,EditorEngine};
    /// let doc=document([paragraph([])])?;
    /// let at=TextBlockPosition{block:doc.blocks()[0],offset:0,affinity:Affinity::Downstream};
    /// let editor=EditorEngine::new(doc,BlockSpan::caret(at))?;
    ///
    /// let count=editor.operation_count();
    ///
    /// assert_eq!(count,0);
    /// # Ok::<(),Box<dyn std::error::Error>>(())
    /// ```
    pub fn operation_count(&self) -> usize {
        self.replica.log.len()
    }

    /// Read a single operation without expanding unrelated pages.
    ///
    /// ```
    /// use stratalith_core::{builder::*,Affinity,BlockSpan,TextBlockPosition,EditorEngine};
    /// let doc=document([paragraph([])])?;
    /// let at=TextBlockPosition{block:doc.blocks()[0],offset:0,affinity:Affinity::Downstream};
    /// let editor=EditorEngine::new(doc,BlockSpan::caret(at))?;
    ///
    /// let op=editor.operation_at(0);
    ///
    /// assert!(op.is_none());
    /// # Ok::<(),Box<dyn std::error::Error>>(())
    /// ```
    pub fn operation_at(&self, index: usize) -> Option<&crate::collaboration::DocumentOperation> {
        self.replica.log.at(index)
    }

    /// Override the automatically assigned writer with a fresh host-provided ID.
    /// This never rewrites previously committed operations.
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
    #[cfg(any(feature = "collaboration", test))]
    pub fn start_sharing(&mut self, writer: [u8; 16]) -> Result<(), EditorError> {
        if writer == [0; 16] || self.replica.log.has_writer(writer) {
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
    #[cfg(any(feature = "collaboration", test))]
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
    #[cfg(any(feature = "collaboration", test))]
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
    #[cfg(any(feature = "collaboration", test))]
    pub fn apply_remote_checked(
        &mut self,
        op: &DocumentOperation,
        selection: Selection,
        accepts: impl Fn(&Document, &Document) -> bool,
    ) -> Result<ApplyOutcome, EditorError> {
        self.apply_remote_impl(op, selection, Some(&accepts))
    }

    #[cfg(any(feature = "collaboration", test))]
    fn apply_remote_impl(
        &mut self,
        op: &DocumentOperation,
        selection: Selection,
        check: Option<StructureCheck<'_>>,
    ) -> Result<ApplyOutcome, EditorError> {
        if selection != self.selection {
            self.view().validate(selection)?;
        }
        if op.id.writer == self.writer && !self.replica.log.contains(&op.id) {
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

    // Incoming operations only close a typing group. The undo stack and
    // local journal stay intact. Rebuild CRDT indexes only on a failed batch.
    #[cfg(feature = "collaboration")]
    pub(crate) fn rollback_remote(&self) -> impl FnOnce(&mut Self) + use<> {
        let count = self.operation_count();
        let selection = self.selection;
        let group_open = self.history.group_open();
        let clock = self.clock.clone();
        let document = self.document.clone();
        let ids = self.replica.ids.clone();
        move |editor| {
            if editor.operation_count() != count {
                editor.replica.restore_prefix(count);
                editor.replica.ids = ids;
                editor.document = document;
            }
            editor.clock = clock;
            editor.selection = selection;
            editor.history.restore_group_open(group_open);
        }
    }

    fn apply_history(&mut self, command: HistoryCommand) -> Result<(), EditorError> {
        self.history.seek(command, &self.replica)?;
        self.history
            .try_apply(command, |group| {
                let undone = matches!(command, HistoryCommand::Undo);
                let id = issue_operation_id(self.writer, &mut self.clock)?;
                let op =
                    self.replica
                        .prepare_set_undone(id, group.ids(&self.replica).collect(), undone);
                self.replica.apply(&mut self.document, &op)?;
                self.journal.insert(id, snapshot::LocalEdit::Toggle);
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
        let before = self.capture_selection(before);
        self.replica.apply(&mut self.document, &op)?;
        let after = Selection::from_positions(
            &self.replica,
            MappedDocument::new(&self.document, &self.replica.ids),
            BlockSpan::caret(after),
        );
        self.record_edit(id, before, self.capture_selection(after), typing_at);
        Ok(())
    }

    fn record_edit(
        &mut self,
        id: OperationId,
        before: snapshot::SavedSelection,
        after: snapshot::SavedSelection,
        typing_at: Option<Duration>,
    ) {
        let extend = self
            .history
            .open_group_mut()
            .is_some_and(|g| g.continues_typing(before.live, typing_at));
        self.journal.insert(
            id,
            snapshot::LocalEdit::Patch {
                before: (!extend).then_some(before.positions),
                after: after.positions,
            },
        );
        self.push_history(id, before.live, after.live, typing_at, extend);
    }

    fn push_history(
        &mut self,
        id: OperationId,
        before: Selection,
        after: Selection,
        typing_at: Option<Duration>,
        extend: bool,
    ) {
        let row = self.replica.log.index(&id);
        if extend {
            let group = self
                .history
                .open_group_mut()
                .expect("continuation of an open edit");
            group.rows.push(row);
            group.after = after;
            group.last_typing_at = typing_at;
        } else {
            self.history.record(EditGroup {
                rows: GroupRows::from_iter([row]),
                before,
                after,
                last_typing_at: typing_at,
                list_split_depth: None,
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

// The log order is append-only. Store intervals of its row numbers and
// resolve IDs only when an undo operation actually needs them on the wire.
#[derive(Default)]
struct GroupRows(Vec<std::ops::Range<usize>>);

impl GroupRows {
    fn push(&mut self, row: usize) {
        if let Some(last) = self.0.last_mut()
            && last.end == row
        {
            last.end += 1;
        } else {
            self.0.push(row..row + 1);
        }
    }
}

impl FromIterator<usize> for GroupRows {
    fn from_iter<I: IntoIterator<Item = usize>>(rows: I) -> Self {
        let mut group = Self::default();
        for row in rows {
            group.push(row);
        }
        group
    }
}

struct EditGroup {
    // Number of inline ancestors split along with the list item, including the leaf.
    list_split_depth: Option<usize>,
    rows: GroupRows,
    before: Selection,
    after: Selection,
    last_typing_at: Option<Duration>,
}

// Every open, including a fork of the same saved log, starts a new origin.
#[cfg(not(target_arch = "wasm32"))]
fn fresh_writer() -> [u8; 16] {
    use std::hash::{BuildHasher, RandomState};
    use std::sync::atomic::{AtomicUsize, Ordering};
    static NEXT: AtomicUsize = AtomicUsize::new(1);
    let serial = NEXT.fetch_add(1, Ordering::Relaxed);
    let state = RandomState::new();
    let mut id = [0; 16];
    for (i, half) in id.chunks_exact_mut(8).enumerate() {
        half.copy_from_slice(
            &state
                .hash_one((std::process::id(), serial, i))
                .to_le_bytes(),
        );
    }
    id
}

#[cfg(target_arch = "wasm32")]
fn fresh_writer() -> [u8; 16] {
    #[link(wasm_import_module = "host")]
    unsafe extern "C" {
        fn writer_id(output: *mut u8);
    }
    let mut writer = [0; 16];
    // SAFETY: the browser fills exactly 16 bytes synchronously.
    unsafe { writer_id(writer.as_mut_ptr()) };
    writer
}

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
    fn ids<'a>(&'a self, replica: &'a Replica) -> impl Iterator<Item = OperationId> + 'a {
        self.rows
            .0
            .iter()
            .cloned()
            .flatten()
            .map(|row| replica.log.id_at(row))
    }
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
    mod scenarios;
    mod selection;
    mod snapshot;
    mod typing;
    mod undo;

    use super::*;
    use crate::builder::{block, document, paragraph, strong, text, text_block};
    use crate::{Edit, HeadingLevel, NodeId, NodeKind};
    use stratalith_document::kind;

    fn tree(document: &Document) -> Vec<(&crate::NodeKind, usize)> {
        document
            .walk()
            .map(|n| (n.kind(), n.children().len()))
            .collect()
    }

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
}
