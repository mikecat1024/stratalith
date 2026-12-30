//! Deltalith’s operation-based text CRDT. Replacements address observed scalar IDs,
//! and selective undo controls which insertions and deletions are visible.
//! Replicas order concurrent siblings by logical timestamp and element identity.
//! The local run storage and visible-offset index can be rebuilt without changing those IDs.

mod revision;
mod union;
pub use revision::{TextRevision, TextSplice};

use std::fmt;
use std::ops::Range;

use crate::operation_log::{ApplyOutcome, OperationLog, RecordError, RevisionId};
use crate::undo::UndoneGroups;
use union::UnionString;

/// An operation within one writer's numbered update. The writer UUID is
/// unique to a tab or process that issues updates.
#[derive(Clone, Copy, Debug, Hash, Eq, Ord, PartialEq, PartialOrd)]
pub struct OperationId {
    pub writer: [u8; 16],
    pub sequence: u64,
    pub operation: u32,
}

/// Identifies a Unicode scalar, ordered by insertion ID and then zero-based scalar index.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct ElementId {
    pub insertion: OperationId,
    pub character: u32,
}

impl ElementId {
    // At equal Lamport timestamps, siblings are ordered by
    // writer and scalar index. The remaining fields break ties within a writer.
    fn sibling_order(&self, timestamp: u64) -> (u64, [u8; 16], u32, u32, u64) {
        (
            timestamp,
            self.insertion.writer,
            self.character,
            self.insertion.operation,
            self.insertion.sequence,
        )
    }
}

/// Inclusive scalar interval in one insertion. Concurrent inserts inside
/// this interval keep their own identity and are not part of a deletion.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ElementSpan {
    pub first: ElementId,
    pub last: u32,
}

impl ElementSpan {
    fn push(spans: &mut Vec<Self>, first: ElementId, last: u32) {
        if let Some(prev) = spans.last_mut()
            && prev.first.insertion == first.insertion
            && prev.last.checked_add(1) == Some(first.character)
        {
            prev.last = last;
        } else {
            spans.push(Self { first, last });
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum TextEdit {
    /// Deletes the observed elements and inserts text at the original anchor.
    Replace {
        /// The preceding element, or `None` at the start of the text.
        insert_after: Option<ElementId>,
        deletes: Vec<ElementSpan>,
        text: String,
    },
    /// One revision changes the visibility of every edit in a local undo group.
    SetUndone {
        targets: Vec<OperationId>,
        undone: bool,
    },
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TextOperation {
    pub id: OperationId,
    pub timestamp: u64,
    pub edit: TextEdit,
}

#[derive(Debug, Eq, PartialEq)]
pub enum ApplyError {
    /// Retry after the referenced operation has arrived.
    MissingDependency(OperationId),
    /// The referenced operation cannot supply this element.
    InvalidElement(ElementId),
    ConflictingOperation(OperationId),
    TooManyCharacters,
}

impl fmt::Display for ApplyError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::MissingDependency(id) => write!(f, "waiting for operation {id:?}"),
            Self::InvalidElement(id) => write!(f, "invalid text element {id:?}"),
            Self::ConflictingOperation(id) => write!(f, "conflicting operation {id:?}"),
            Self::TooManyCharacters => f.write_str("character index exceeds u32::MAX"),
        }
    }
}

impl std::error::Error for ApplyError {}

/// Retains the original insertions and individual deletion marks for selective
/// undo. A hidden element continues to anchor other writers' insertions.
pub struct TextReplica<History = OperationLog<OperationId, TextOperation>> {
    state: TextState,
    history: History,
}

impl Default for TextReplica {
    fn default() -> Self {
        Self {
            state: TextState::default(),
            history: OperationLog::default(),
        }
    }
}

/// A leaf whose parent document already owns the operation archive.
/// Only the standalone replica exposes revisions and historical records.
pub type TextProjection = TextReplica<()>;

mod projection;
pub use projection::TextLoader;

#[derive(Default)]
struct TextState {
    union: UnionString,
    // Each replacement is one undo group, including both sides of a selection replacement.
    undone_groups: UndoneGroups<OperationId, (u64, OperationId)>,
}

impl<History> TextReplica<History> {
    /// Counts visible Unicode scalars in the current revision.
    ///
    /// ```
    /// use deltalith_replica::text::TextReplica;
    /// let replica = TextReplica::default();
    ///
    /// let result = replica.visible_len();
    ///
    /// assert_eq!(result, 0);
    /// ```
    pub fn visible_len(&self) -> usize {
        self.state.union.visible_len()
    }

    /// Looks up the scalar at a zero-based visible offset. The end has no scalar.
    ///
    /// ```
    /// use deltalith_replica::text::TextReplica;
    /// let replica = TextReplica::default();
    ///
    /// let result = replica.element_at(0);
    ///
    /// assert_eq!(result, None);
    /// ```
    pub fn element_at(&self, offset: usize) -> Option<ElementId> {
        self.state.union.visible_at(offset)
    }

    /// A visible scalar occupies one offset. A hidden scalar occupies an
    /// empty range at its current position. An unknown ID returns `None`.
    ///
    /// ```
    /// use deltalith_replica::text::{ElementId, OperationId, TextOperation, TextReplica};
    /// let mut text = TextReplica::default();
    /// let id = OperationId { writer: [1; 16], sequence: 1, operation: 0 };
    ///
    /// let unknown = text.visible_range_of(ElementId { insertion: id, character: 0 });
    /// text.apply(&TextOperation { id, timestamp: 1,
    ///     edit: text.prepare_replace(0..0, "猫🌱".into()).unwrap() }).unwrap();
    /// let plant = text.element_at(1).unwrap();
    /// let visible = text.visible_range_of(plant);
    /// text.apply(&TextOperation { id: OperationId { sequence: 2, ..id }, timestamp: 2,
    ///     edit: text.prepare_replace(1..2, String::new()).unwrap() }).unwrap();
    /// let deleted = text.visible_range_of(plant);
    ///
    /// assert_eq!(unknown, None);
    /// assert_eq!(visible, Some(1..2));
    /// assert_eq!(deleted, Some(1..1));
    /// ```
    pub fn visible_range_of(&self, id: ElementId) -> Option<Range<usize>> {
        self.state.union.visible_range_of(id)
    }

    /// Groups the visible scalars in a half-open range into insertion spans
    /// in document order. Reversed or out-of-bounds ranges return `None`.
    ///
    /// ```
    /// use deltalith_replica::text::TextReplica;
    /// let text = TextReplica::default();
    /// for (range, expected) in [(0..0, Some(vec![])), (0..1, None)] {
    ///
    ///     let spans = text.element_spans(range);
    ///
    ///     assert_eq!(spans, expected);
    /// }
    /// ```
    pub fn element_spans(&self, range: Range<usize>) -> Option<Vec<ElementSpan>> {
        self.state.union.head_spans(range)
    }

    /// Resolves a half-open range of currently visible Unicode scalars.
    /// Returns `None` for a reversed or out-of-bounds range.
    ///
    /// ```
    /// use deltalith_replica::text::{TextReplica, TextEdit};
    /// let replica = TextReplica::default();
    ///
    /// let edit = replica.prepare_replace(0..0, "hello".into()).unwrap();
    ///
    /// assert!(matches!(edit, TextEdit::Replace { deletes, .. } if deletes.is_empty()));
    /// ```
    pub fn prepare_replace(&self, range: Range<usize>, text: String) -> Option<TextEdit> {
        TextRevision::head(&self.state).prepare_replace(range, text)
    }

    /// ```
    /// use deltalith_replica::text::TextReplica;
    ///
    /// let replica = TextReplica::default();
    ///
    /// let visible = replica.text();
    ///
    /// assert_eq!(visible, "");
    /// ```
    pub fn text(&self) -> String {
        TextRevision::head(&self.state).text()
    }
}

impl TextReplica {
    /// Checks a replacement's references without applying or recording it.
    /// Undo updates are rejected here.
    ///
    /// ```
    /// use deltalith_replica::text::{OperationId, TextReplica};
    /// let text = TextReplica::default();
    /// let id = OperationId { writer: [1; 16], sequence: 1, operation: 0 };
    /// let edit = text.prepare_replace(0..0, "a".into()).unwrap();
    ///
    /// let result = text.validate_replace(id, &edit);
    ///
    /// assert_eq!(result, Ok(()));
    /// assert!(text.operations().is_empty());
    /// ```
    pub fn validate_replace(&self, id: OperationId, edit: &TextEdit) -> Result<(), ApplyError> {
        let TextEdit::Replace {
            insert_after,
            deletes,
            text,
        } = edit
        else {
            return Err(ApplyError::ConflictingOperation(id));
        };
        self.state
            .validate_replace(id, *insert_after, deletes, text, |id| {
                self.history.get(id).is_some()
            })
    }
    /// Saves the local version observed by a reader.
    ///
    /// ```
    /// use deltalith_replica::text::TextReplica;
    /// let text = TextReplica::default();
    ///
    /// let base = text.head_revision();
    ///
    /// assert_eq!(text.at_revision(&base).unwrap().text(), "");
    /// ```
    pub fn head_revision(&self) -> RevisionId {
        self.history.head_revision()
    }

    /// Resolves a saved revision against this replica's current head. A handle
    /// belonging to a different replica returns `None`.
    ///
    /// ```
    /// use deltalith_replica::text::TextReplica;
    /// let text = TextReplica::default();
    /// let remote = TextReplica::default().head_revision();
    ///
    /// let view = text.at_revision(&remote);
    ///
    /// assert!(view.is_none());
    /// ```
    pub fn at_revision(&self, revision: &RevisionId) -> Option<TextRevision<'_>> {
        let records = self.history.records_at(revision)?;
        if records.len() == self.operations().len() {
            return Some(TextRevision::head(&self.state));
        }
        Some(TextRevision::at(&self.state, records))
    }

    /// All accepted operations, including undo and redo, in local application
    /// order. Redelivering an operation does not append it again.
    ///
    /// ```
    /// use deltalith_replica::text::TextReplica;
    /// let replica = TextReplica::default();
    ///
    /// let operations = replica.operations();
    ///
    /// assert!(operations.is_empty());
    /// ```
    pub fn operations(&self) -> &[TextOperation] {
        self.history.records()
    }

    /// Applies an edit atomically on its originating replica or a peer. Reuse
    /// the original operation on retry. Undo and redo may precede their target.
    ///
    /// ```
    /// use deltalith_replica::text::{
    ///     OperationId, TextReplica, TextOperation,
    /// };
    /// use deltalith_crdt::LamportClock;
    /// use deltalith_replica::operation_log::ApplyOutcome;
    ///
    /// let mut clock = LamportClock::default();
    /// let mut alice = TextReplica::default();
    /// let mut bob = TextReplica::default();
    /// let op = TextOperation {
    ///     id: OperationId { writer: [1; 16], sequence: 1, operation: 0 },
    ///     timestamp: clock.tick().unwrap(),
    ///     edit: alice.prepare_replace(0..0, "猫🌱".into()).unwrap(),
    /// };
    ///
    /// alice.apply(&op).unwrap();
    /// bob.apply(&op).unwrap();
    /// let replay = bob.apply(&op);
    ///
    /// assert_eq!(replay, Ok(ApplyOutcome::Duplicate));
    /// assert_eq!(alice.text(), bob.text());
    /// assert_eq!(bob.text(), "猫🌱");
    /// ```
    pub fn apply(&mut self, operation: &TextOperation) -> Result<ApplyOutcome, ApplyError> {
        self.history
            .try_record(operation.id, operation, |prior| {
                self.state.apply(operation, |id| prior.get(id).is_some())
            })
            .map_err(|error| match error {
                RecordError::ConflictingId => ApplyError::ConflictingOperation(operation.id),
                RecordError::Apply(error) => error,
            })
    }
}

impl TextState {
    fn apply(
        &mut self,
        operation: &TextOperation,
        known: impl Fn(&OperationId) -> bool,
    ) -> Result<(), ApplyError> {
        match &operation.edit {
            TextEdit::Replace {
                insert_after,
                deletes,
                text,
            } => self.replace(operation, *insert_after, deletes, text, known)?,
            TextEdit::SetUndone { .. } => {
                operation.update_undo_groups(&mut self.undone_groups)?;
                self.union.index(&self.undone_groups);
            }
        }
        Ok(())
    }

    fn validate_replace(
        &self,
        operation: OperationId,
        after: Option<ElementId>,
        deletes: &[ElementSpan],
        text: &str,
        known: impl Fn(&OperationId) -> bool,
    ) -> Result<(), ApplyError> {
        if text.chars().count().saturating_sub(1) > u32::MAX as usize {
            return Err(ApplyError::TooManyCharacters);
        }
        let validate = |id: ElementId| {
            if self.union.contains(id) {
                return Ok(());
            }
            if id.insertion == operation || known(&id.insertion) {
                return Err(ApplyError::InvalidElement(id));
            }
            Err(ApplyError::MissingDependency(id.insertion))
        };
        let after = after.filter(|_| !text.is_empty());
        if let Some(id) = after {
            validate(id)?;
        }
        for span in deletes {
            if span.last < span.first.character {
                return Err(ApplyError::InvalidElement(span.first));
            }
            validate(span.first)?;
            validate(ElementId {
                character: span.last,
                ..span.first
            })?;
        }
        Ok(())
    }

    fn replace(
        &mut self,
        operation: &TextOperation,
        after: Option<ElementId>,
        deletes: &[ElementSpan],
        text: &str,
        known: impl Fn(&OperationId) -> bool,
    ) -> Result<(), ApplyError> {
        self.validate_replace(operation.id, after, deletes, text, known)?;
        let after = after.filter(|_| !text.is_empty());
        self.union
            .replace(operation, after, deletes, text, &self.undone_groups);
        Ok(())
    }
}

impl TextOperation {
    fn update_undo_groups(
        &self,
        groups: &mut UndoneGroups<OperationId, (u64, OperationId)>,
    ) -> Result<(), ApplyError> {
        let TextEdit::SetUndone { targets, undone } = &self.edit else {
            return Ok(());
        };
        for &target in targets {
            groups
                .set_undone(target, (self.timestamp, self.id), *undone)
                .map_err(|_| ApplyError::ConflictingOperation(self.id))?;
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn op(writer: u8, sequence: u64, timestamp: u64, edit: TextEdit) -> TextOperation {
        TextOperation {
            id: OperationId {
                writer: [writer; 16],
                sequence,
                operation: 0,
            },
            timestamp,
            edit,
        }
    }

    fn replace(replica: &TextReplica, offsets: Range<usize>, text: &str) -> TextEdit {
        replica.prepare_replace(offsets, text.into()).unwrap()
    }

    fn set_undone(target: OperationId, undone: bool) -> TextEdit {
        TextEdit::SetUndone {
            targets: vec![target],
            undone,
        }
    }

    fn seeded(text: &str) -> (TextReplica, TextOperation) {
        let mut replica = TextReplica::default();
        let seed = op(0, 1, 1, replace(&replica, 0..0, text));
        replica.apply(&seed).unwrap();
        (replica, seed)
    }

    #[test]
    fn checkpoint_reconstructs_splits_from_interior_anchors_and_deletions() {
        let (mut source, seed) = seeded("abcdef");
        let middle = op(2, 2, 2, replace(&source, 1..1, "🌱"));
        source.apply(&middle).unwrap();
        let delete = op(1, 3, 3, replace(&source, 3..5, ""));
        source.apply(&delete).unwrap();
        let mut loader = TextLoader::default();

        for operation in [seed, middle, delete] {
            loader.push(&operation).unwrap();
        }
        let restored = loader.finish();

        assert_eq!(restored.text(), "a🌱bef");
        assert_eq!(restored.element_spans(0..5), source.element_spans(0..5));
    }

    #[test]
    fn a_large_deletion_is_one_interval_and_keeps_concurrent_text_inside_it() {
        let initial = "猫".repeat(4096);
        let (mut alice, seed) = seeded(&initial);
        let mut bob = TextReplica::default();
        bob.apply(&seed).unwrap();
        let base = alice.head_revision();
        let append = op(
            2,
            1,
            2,
            bob.prepare_replace(1024..1024, "!".into()).unwrap(),
        );
        bob.apply(&append).unwrap();
        alice.apply(&append).unwrap();
        let edit = alice
            .at_revision(&base)
            .unwrap()
            .prepare_replace(1..4095, String::new())
            .unwrap();
        let cut = op(1, 2, 3, edit);

        alice.apply(&cut).unwrap();
        bob.apply(&cut).unwrap();

        assert!(matches!(&cut.edit, TextEdit::Replace { deletes, .. } if deletes.len() == 1));
        assert_eq!(alice.text(), "猫!猫");
        assert_eq!(alice.text(), bob.text());
        assert_eq!(alice.at_revision(&base).unwrap().text(), initial);
    }

    #[test]
    fn a_replacement_with_a_missing_final_range_is_atomic() {
        let (mut replica, seed) = seeded("abc");
        let base = replica.head_revision();
        let first = ElementId {
            insertion: seed.id,
            character: 0,
        };
        let op = op(
            1,
            1,
            2,
            TextEdit::Replace {
                insert_after: Some(first),
                deletes: vec![
                    ElementSpan { first, last: 0 },
                    ElementSpan { first, last: 5 },
                ],
                text: "x".into(),
            },
        );

        let result = replica.apply(&op);

        assert_eq!(
            result,
            Err(ApplyError::InvalidElement(ElementId {
                character: 5,
                ..first
            }))
        );
        assert_eq!(replica.head_revision(), base);
        assert_eq!(replica.text(), "abc");
    }

    #[test]
    fn equal_timestamp_siblings_from_one_writer_compare_scalar_before_sequence() {
        let (mut replica, _) = seeded("ab");
        let insert = op(0, 2, 1, replace(&replica, 1..1, "x"));

        replica.apply(&insert).unwrap();

        assert_eq!(replica.text(), "abx");
    }

    #[test]
    fn run_splits_preserve_scalar_sibling_order_in_both_deliveries() {
        let (origin, seed) = seeded("abcd");
        let left = op(1, 1, 4, origin.prepare_replace(2..2, "🐈!".into()).unwrap());
        let right = op(
            2,
            1,
            4,
            origin.prepare_replace(2..2, "猫🌱".into()).unwrap(),
        );
        let inside = op(
            3,
            1,
            5,
            TextEdit::Replace {
                insert_after: Some(ElementId {
                    insertion: left.id,
                    character: 0,
                }),
                deletes: vec![],
                text: "+".into(),
            },
        );
        for delivery in [[&left, &inside, &right], [&right, &left, &inside]] {
            let mut replica = TextReplica::default();
            replica.apply(&seed).unwrap();

            for operation in delivery {
                replica.apply(operation).unwrap();
            }

            assert_eq!(replica.text(), "ab猫🌱🐈+!cd");
        }
    }

    #[test]
    fn revision_delta_preserves_unchanged_elements_between_unicode_edits() {
        let (mut replica, _) = seeded("猫🌱a猫");
        let base = replica.head_revision();
        let first = op(1, 1, 2, replace(&replica, 0..1, "🐈"));
        replica.apply(&first).unwrap();
        let last = op(1, 2, 3, replace(&replica, 3..4, ""));
        replica.apply(&last).unwrap();
        let view = replica.at_revision(&base).unwrap();

        let splices = view.delta_to_head();
        let mut rebuilt: Vec<_> = view.text().chars().collect();
        for splice in splices.iter().rev() {
            rebuilt.splice(splice.range.clone(), splice.insert.chars());
        }

        assert_eq!(view.text(), "猫🌱a猫");
        assert_eq!(
            splices,
            [
                TextSplice {
                    range: 0..1,
                    insert: "🐈".into()
                },
                TextSplice {
                    range: 3..4,
                    insert: String::new()
                },
            ]
        );
        assert_eq!(rebuilt.into_iter().collect::<String>(), replica.text());
    }

    #[test]
    fn replacement_prepared_from_an_old_revision_preserves_an_intervening_insertion() {
        let (mut replica, _) = seeded("ab");
        let base = replica.head_revision();
        let middle = op(2, 1, 2, replace(&replica, 1..1, "x"));
        replica.apply(&middle).unwrap();
        let edit = replica
            .at_revision(&base)
            .unwrap()
            .prepare_replace(0..2, "c".into())
            .unwrap();
        let replacement = op(1, 1, 3, edit);

        replica.apply(&replacement).unwrap();

        assert_eq!(replica.text(), "cx");
        assert_eq!(replica.at_revision(&base).unwrap().text(), "ab");
    }

    #[test]
    fn saved_revision_keeps_an_undo_received_before_its_target() {
        let (mut replica, seed) = seeded("a");
        let deletion = op(1, 1, 2, replace(&replica, 0..1, ""));
        let undo = op(1, 2, 3, set_undone(deletion.id, true));
        replica.apply(&undo).unwrap();
        replica.apply(&deletion).unwrap();
        let undone = replica.head_revision();
        let redo = op(1, 3, 4, set_undone(deletion.id, false));
        replica.apply(&redo).unwrap();
        replica.apply(&seed).unwrap();

        let view = replica.at_revision(&undone).unwrap();

        assert_eq!(view.text(), "a");
        assert_eq!(
            view.delta_to_head(),
            [TextSplice {
                range: 0..1,
                insert: String::new()
            }]
        );
    }

    #[test]
    fn history_keeps_undone_edits_and_replays_in_local_commit_order() {
        let (mut replica, seed) = seeded("a");
        let first = op(2, 1, 2, replace(&replica, 1..1, "b"));
        replica.apply(&first).unwrap();
        let undo = op(2, 2, 3, set_undone(first.id, true));
        replica.apply(&undo).unwrap();
        let next = op(1, 1, 4, replace(&replica, 1..1, "c"));
        replica.apply(&next).unwrap();
        replica.apply(&first).unwrap();
        let mut restored = TextReplica::default();

        let operations = replica.operations();
        for operation in operations {
            restored.apply(operation).unwrap();
        }

        assert_eq!(operations, &[seed, first, undo, next]);
        assert_eq!(restored.text(), "ac");
    }

    #[test]
    fn offline_edits_converge_after_exchange_and_selective_undo() {
        let (mut alice, seed) = seeded("ab");
        let mut bob = TextReplica::default();
        bob.apply(&seed).unwrap();
        let prefix = op(1, 1, 2, replace(&alice, 0..0, "x"));
        let suffix = op(2, 1, 2, replace(&bob, 2..2, "y"));
        let undo = op(1, 2, 3, set_undone(prefix.id, true));

        alice.apply(&prefix).unwrap();
        bob.apply(&suffix).unwrap();
        alice.apply(&suffix).unwrap();
        bob.apply(&prefix).unwrap();
        let merged = [alice.text(), bob.text()];
        alice.apply(&undo).unwrap();
        bob.apply(&undo).unwrap();
        let replay = bob.apply(&prefix);

        assert_eq!(merged, ["xaby", "xaby"]);
        assert_eq!(replay, Ok(ApplyOutcome::Duplicate));
        assert_eq!([alice.text(), bob.text()], ["aby", "aby"]);
        assert_eq!(
            alice.prepare_replace(2..3, String::new()),
            bob.prepare_replace(2..3, String::new())
        );
    }

    #[test]
    fn undoing_a_replacement_preserves_a_concurrent_insertion_inside_its_range() {
        let (base, seed) = seeded("abc");
        let edit = op(1, 1, 2, replace(&base, 1..3, "猫🌱"));
        let concurrent = op(2, 1, 2, replace(&base, 2..2, "x"));
        let undo = op(1, 2, 3, set_undone(edit.id, true));
        for delivery in [[&edit, &concurrent], [&concurrent, &edit]] {
            let mut replica = TextReplica::default();
            replica.apply(&seed).unwrap();

            for operation in delivery {
                replica.apply(operation).unwrap();
            }
            let merged = replica.text();
            replica.apply(&undo).unwrap();

            assert_eq!(merged, "a猫🌱x");
            assert_eq!(replica.text(), "abxc");
        }
    }

    #[test]
    fn undoing_a_deletion_keeps_the_other_writers_deletion() {
        let (base, seed) = seeded("ab");
        let both = op(1, 1, 2, replace(&base, 0..2, ""));
        let second = op(2, 1, 2, replace(&base, 1..2, ""));
        let undo = op(1, 2, 3, set_undone(both.id, true));
        for delivery in [
            [&both, &second, &undo],
            [&undo, &second, &both],
            [&second, &both, &undo],
        ] {
            let mut replica = TextReplica::default();
            replica.apply(&seed).unwrap();

            for operation in delivery {
                replica.apply(operation).unwrap();
                replica.apply(operation).unwrap();
            }

            assert_eq!(replica.text(), "a");
        }
    }

    #[test]
    fn redo_wins_by_timestamp_then_operation_id_even_before_the_target_arrives() {
        for redo_timestamp in [3, 4] {
            let (base, seed) = seeded("a");
            let deletion = op(1, 1, 2, replace(&base, 0..1, ""));
            let undo = op(1, 2, 3, set_undone(deletion.id, true));
            let redo = op(1, 3, redo_timestamp, set_undone(deletion.id, false));
            for delivery in [
                [&undo, &redo, &deletion],
                [&redo, &deletion, &undo],
                [&deletion, &undo, &redo],
            ] {
                let mut replica = TextReplica::default();
                replica.apply(&seed).unwrap();

                for operation in delivery {
                    replica.apply(operation).unwrap();
                }

                assert_eq!(replica.text(), "");
            }
        }
    }

    #[test]
    fn ranges_count_visible_scalars_through_hidden_predecessors() {
        let (mut replica, seed) = seeded("a🌱");
        let cat = op(1, 1, 2, replace(&replica, 1..1, "猫"));
        replica.apply(&cat).unwrap();
        let hide = op(0, 2, 3, set_undone(seed.id, true));

        replica.apply(&hide).unwrap();
        let additional = op(2, 1, 4, replace(&replica, 1..1, "x"));
        replica.apply(&additional).unwrap();

        assert_eq!(
            additional.edit,
            TextEdit::Replace {
                insert_after: Some(ElementId {
                    insertion: cat.id,
                    character: 0
                }),
                deletes: vec![],
                text: "x".into(),
            }
        );
        assert_eq!(replica.text(), "猫x");
    }

    #[test]
    fn reversed_and_out_of_bounds_ranges_do_not_resolve_partial_targets() {
        let (replica, _) = seeded("猫");
        for (start, end) in [(1, 0), (0, 2), (2, 2)] {
            let offsets = start..end;

            let edit = replica.prepare_replace(offsets, String::new());

            assert!(edit.is_none());
        }
    }

    #[test]
    fn missing_replacement_targets_leave_both_parts_pending_for_retry() {
        let (mut author, seed) = seeded("a");
        let tail = op(1, 1, 2, replace(&author, 1..1, "b"));
        author.apply(&tail).unwrap();
        let replacement = op(2, 1, 3, replace(&author, 0..2, "猫"));
        let mut peer = TextReplica::default();
        peer.apply(&seed).unwrap();

        let pending = peer.apply(&replacement);
        let before_retry = peer.text();
        peer.apply(&tail).unwrap();
        let retried = peer.apply(&replacement);

        assert_eq!(pending, Err(ApplyError::MissingDependency(tail.id)));
        assert_eq!(before_retry, "a");
        assert_eq!(retried, Ok(ApplyOutcome::Applied));
        assert_eq!(peer.text(), "猫");
    }

    #[test]
    fn deleting_observed_targets_does_not_require_the_adjacent_insertion() {
        let (mut author, seed) = seeded("a🌱");
        let middle = op(1, 1, 2, replace(&author, 1..1, "猫"));
        author.apply(&middle).unwrap();
        let deletion = op(2, 1, 3, replace(&author, 2..3, ""));
        let mut peer = TextReplica::default();
        peer.apply(&seed).unwrap();

        let result = peer.apply(&deletion);
        let before_middle = peer.text();
        peer.apply(&middle).unwrap();

        assert_eq!(result, Ok(ApplyOutcome::Applied));
        assert_eq!(before_middle, "a");
        assert_eq!(peer.text(), "a猫");
    }

    #[test]
    fn a_known_operation_cannot_supply_an_out_of_bounds_element() {
        let (mut replica, seed) = seeded("a");
        let missing = ElementId {
            insertion: seed.id,
            character: 1,
        };
        let insertion = op(
            1,
            1,
            2,
            TextEdit::Replace {
                insert_after: Some(missing),
                deletes: vec![],
                text: "x".into(),
            },
        );

        let result = replica.apply(&insertion);

        assert_eq!(result, Err(ApplyError::InvalidElement(missing)));
        assert_eq!(replica.text(), "a");
    }

    #[test]
    fn reusing_an_operation_id_requires_the_entire_original_edit() {
        let (base, seed) = seeded("abc");
        let edit = op(1, 1, 2, replace(&base, 1..2, "猫🌱"));
        for conflict in [
            replace(&base, 1..2, "猫"),
            replace(&base, 1..2, "猫🌱x"),
            replace(&base, 1..3, "猫🌱"),
            set_undone(seed.id, true),
        ] {
            let mut replica = TextReplica::default();
            replica.apply(&seed).unwrap();
            replica.apply(&edit).unwrap();
            let altered = TextOperation {
                edit: conflict,
                ..edit.clone()
            };

            let result = replica.apply(&altered);

            assert_eq!(result, Err(ApplyError::ConflictingOperation(edit.id)));
            assert_eq!(replica.text(), "a猫🌱c");
        }
    }
}
