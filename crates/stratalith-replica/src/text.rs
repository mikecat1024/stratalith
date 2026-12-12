//! Stratalith’s operation-based text CRDT. Replacements address observed scalar IDs,
//! and selective undo controls which insertions and deletions are visible.
//! Replicas order concurrent siblings by logical timestamp and element identity.
//! The local run storage and visible-offset index can be rebuilt without changing those IDs.

mod admission;
mod attach;
mod cut;
mod deletion;
mod element;
mod historical;
mod membership;
mod past_text;
mod reindex;
mod revision;
mod run;
mod sibling;
mod splice;
mod state;
mod tail;
mod union;
mod visible;
mod visibility;
pub use admission::ApplyError;
pub use element::{ElementId, ElementSpan, OperationId, TextEdit, TextOperation};
pub use revision::TextRevision;
pub use splice::TextSplice;

use std::fmt;
use std::ops::Range;

use state::TextState;
use stratalith_history::{ApplyOutcome, OperationLog, RecordError, RevisionId};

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
#[derive(Default)]
pub struct TextReplica {
    state: TextState,
    history: OperationLog<OperationId, TextOperation>,
}

impl TextReplica {
    /// Counts visible Unicode scalars in the current revision.
    ///
    /// ```
    /// use stratalith_replica::text::TextReplica;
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
    /// use stratalith_replica::text::TextReplica;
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
    /// use stratalith_replica::text::{ElementId, OperationId, TextOperation, TextReplica};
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
    /// use stratalith_replica::text::TextReplica;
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

    /// Checks a replacement's references without applying or recording it.
    /// Undo updates are rejected here.
    ///
    /// ```
    /// use stratalith_replica::text::{OperationId, TextReplica};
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
            .validate_replace(id, *insert_after, deletes, text, &self.history)
            .map(|_| ())
    }
    /// Resolves a half-open range of currently visible Unicode scalars.
    /// Returns `None` for a reversed or out-of-bounds range.
    ///
    /// ```
    /// use stratalith_replica::text::{TextReplica, TextEdit};
    /// let replica = TextReplica::default();
    ///
    /// let edit = replica.prepare_replace(0..0, "hello".into()).unwrap();
    ///
    /// assert!(matches!(edit, TextEdit::Replace { deletes, .. } if deletes.is_empty()));
    /// ```
    pub fn prepare_replace(&self, range: Range<usize>, text: String) -> Option<TextEdit> {
        TextRevision::head(&self.state).prepare_replace(range, text)
    }

    /// Saves the local version observed by a reader.
    ///
    /// ```
    /// use stratalith_replica::text::TextReplica;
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
    /// use stratalith_replica::text::TextReplica;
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

    /// ```
    /// use stratalith_replica::text::TextReplica;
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

    /// All accepted operations, including undo and redo, in local application
    /// order. Redelivering an operation does not append it again.
    ///
    /// ```
    /// use stratalith_replica::text::TextReplica;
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
    /// use stratalith_replica::text::{
    ///     OperationId, TextReplica, TextOperation,
    /// };
    /// use stratalith_crdt::lamport_clock::LamportClock;
    /// use stratalith_history::ApplyOutcome;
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
        let TextEdit::Replace { insert_after, deletes, text } = &operation.edit else {
            return state::apply_undo(&mut self.history, &mut self.state, operation);
        };
        self.history
            .try_record(operation.id, operation, |prior| {
                self.state.replace(operation, *insert_after, deletes, text, prior)
            })
            .map_err(|error| match error {
                RecordError::ConflictingId => ApplyError::ConflictingOperation(operation.id),
                RecordError::Apply(error) => error,
            })
    }
}

impl TextState {
    fn validate_replace(
        &self,
        operation: OperationId,
        after: Option<ElementId>,
        deletes: &[ElementSpan],
        text: &str,
        prior: &OperationLog<OperationId, TextOperation>,
    ) -> Result<Option<ElementId>, ApplyError> {
        admission::replace(operation, after, deletes, text,
            |id| self.union.contains(id), |id| prior.get(&id).is_some())
    }

    fn replace(
        &mut self,
        operation: &TextOperation,
        after: Option<ElementId>,
        deletes: &[ElementSpan],
        text: &str,
        prior: &OperationLog<OperationId, TextOperation>,
    ) -> Result<(), ApplyError> {
        let after = self.validate_replace(operation.id, after, deletes, text, prior)?;
        self.union
            .replace(operation, after, deletes, text, &self.undone_groups);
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
    fn repeated_undo_targets_resolve_independently_of_delivery_order() {
        let (base, seed) = seeded("abc");
        let first = op(1, 1, 2, replace(&base, 0..1, "猫"));
        let second = op(2, 1, 2, replace(&base, 1..2, "🌱"));
        let third = op(3, 1, 2, replace(&base, 2..3, "文"));
        let undo = op(5, 99, 8, TextEdit::SetUndone {
            targets: vec![first.id, second.id, first.id, third.id],
            undone: true,
        });
        let tied = op(6, 1, 8, set_undone(first.id, false));
        let newer = op(4, 1, 9, set_undone(second.id, false));
        for delivery in [
            [&tied, &newer, &undo, &seed, &first, &second, &third],
            [&seed, &first, &second, &third, &undo, &newer, &tied],
        ] {
            let mut replica = TextReplica::default();
            for operation in delivery {
                assert_eq!(replica.apply(operation), Ok(ApplyOutcome::Applied));
            }
            assert_eq!(replica.apply(&undo), Ok(ApplyOutcome::Duplicate));
            assert_eq!(replica.text(), "猫🌱c");
            for (i, (insertion, character)) in [(first.id, 0), (second.id, 0), (seed.id, 2)].into_iter().enumerate() {
                assert_eq!(replica.element_at(i), Some(ElementId { insertion, character }));
            }
        }
    }

    #[test]
    fn redoing_a_deletion_while_its_anchor_is_hidden_preserves_visible_descendants() {
        let (base, seed) = seeded("猫犬");
        let cut = op(1, 1, 2, replace(&base, 0..1, ""));
        let child = op(2, 1, 2, replace(&base, 1..1, "🌱"));
        let hide = op(3, 1, 3, TextEdit::SetUndone {
            targets: vec![seed.id, cut.id, seed.id],
            undone: true,
        });
        let mut replica = TextReplica::default();
        for operation in [&hide, &seed, &cut, &child] {
            replica.apply(operation).unwrap();
        }
        let hidden = replica.head_revision();
        assert_eq!(replica.text(), "🌱");
        let mut redo_cut = op(3, 1, 3, set_undone(cut.id, false));
        redo_cut.id.operation = 1;
        replica.apply(&redo_cut).unwrap();
        assert_eq!(replica.text(), "🌱");
        replica.apply(&op(3, 2, 4, set_undone(seed.id, false))).unwrap();
        assert_eq!(replica.text(), "🌱犬");
        assert_eq!(replica.visible_range_of(base.element_at(0).unwrap()), Some(0..0));
        assert_eq!(replica.element_at(1), base.element_at(1));
        assert_eq!(replica.at_revision(&hidden).unwrap().text(), "🌱");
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
    fn validation_and_apply_report_the_first_bad_reference_without_reserving_the_id() {
        use ApplyError::{InvalidElement, MissingDependency};

        let text = "文🌱".repeat(513);
        let (mut replica, seed) = seeded(&text);
        let hide = op(1, 1, 2, set_undone(seed.id, true));
        replica.apply(&hide).unwrap();
        let revision = replica.head_revision();
        let history = replica.operations().to_vec();
        let id = |character| ElementId { insertion: seed.id, character };
        let span = |first, last| ElementSpan { first, last };
        let attempt = |anchor, deletes| op(2, 1, 3, TextEdit::Replace {
            insert_after: Some(anchor), deletes, text: "猫".into(),
        });
        let anchor = id(1024);
        let retry = attempt(anchor, vec![]);
        let own = ElementId { insertion: retry.id, character: 0 };
        let absent = ElementId { insertion: OperationId { writer: [3; 16], ..seed.id }, character: 7 };
        let non_insert = ElementId { insertion: hide.id, character: 0 };
        for (after, deletes, error) in [
            (absent, vec![span(id(3), 2)], MissingDependency(absent.insertion)),
            (own, vec![span(absent, 7)], InvalidElement(own)),
            (anchor, vec![span(absent, 6)], InvalidElement(absent)),
            (anchor, vec![span(absent, 7), span(id(3), 2)], MissingDependency(absent.insertion)),
            (anchor, vec![span(own, 0)], InvalidElement(own)),
            (anchor, vec![span(non_insert, 0)], InvalidElement(non_insert)),
            (anchor, vec![span(id(1023), 1026), span(absent, 7)], InvalidElement(id(1026))),
        ] {
            let request = attempt(after, deletes);
            assert_eq!(replica.validate_replace(request.id, &request.edit).unwrap_err(), error);
            assert_eq!(replica.apply(&request).unwrap_err(), error);
            assert_eq!(replica.head_revision(), revision);
            assert_eq!(replica.operations(), history);
            assert_eq!(replica.text(), "");
            assert_eq!(replica.visible_range_of(own), None);
            assert_eq!(replica.visible_range_of(anchor), Some(0..0));
        }
        assert_eq!(replica.validate_replace(retry.id, &retry.edit), Ok(()));
        assert_eq!(replica.apply(&retry), Ok(ApplyOutcome::Applied));
        assert_eq!(replica.text(), "猫");
        replica.apply(&op(1, 2, 4, set_undone(seed.id, false))).unwrap();
        assert_eq!(replica.text(), format!("{}文猫🌱", "文🌱".repeat(512)));
    }

    #[test]
    fn empty_input_ignores_an_invalid_anchor_but_still_checks_the_span() {
        let (mut replica, seed) = seeded("猫🌱");
        let id = |character| ElementId { insertion: seed.id, character };
        let cut = |last| op(1, 1, 2, TextEdit::Replace {
            insert_after: Some(id(u32::MAX)),
            deletes: vec![ElementSpan { first: id(0), last }],
            text: String::new(),
        });
        let bad = cut(2);
        assert_eq!(replica.validate_replace(bad.id, &bad.edit), Err(ApplyError::InvalidElement(id(2))));
        assert_eq!(replica.apply(&bad), Err(ApplyError::InvalidElement(id(2))));
        let valid = cut(0);
        assert_eq!(replica.validate_replace(valid.id, &valid.edit), Ok(()));
        assert_eq!(replica.apply(&valid), Ok(ApplyOutcome::Applied));
        assert_eq!(replica.text(), "🌱");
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
    fn accepted_operations_without_text_reserve_ids_after_a_failed_attempt() {
        let (author, seed) = seeded("a");
        let pending = op(1, 1, 2, replace(&author, 1..1, "猫"));
        for (edit, expected) in [(replace(&author, 0..0, ""), "a"), (set_undone(seed.id, true), "")] {
            let mut peer = TextReplica::default();
            assert_eq!(peer.apply(&pending), Err(ApplyError::MissingDependency(seed.id)));
            let first = TextOperation { edit, ..pending.clone() };
            assert_eq!(peer.apply(&first), Ok(ApplyOutcome::Applied));
            peer.apply(&seed).unwrap();
            assert_eq!(peer.text(), expected);
            let revision = peer.head_revision();
            assert_eq!(peer.apply(&first), Ok(ApplyOutcome::Duplicate));
            assert_eq!(peer.apply(&pending), Err(ApplyError::ConflictingOperation(first.id)));
            assert_eq!(peer.head_revision(), revision);
            assert_eq!(peer.operations(), &[first, seed.clone()]);
            assert_eq!(peer.text(), expected);
            assert!(!peer.state.union.contains(ElementId { insertion: pending.id, character: 0 }));
        }
    }

    #[test]
    fn replay_and_conflict_cannot_reuse_hidden_chunk_ids() {
        let text = "猫🌱".repeat(1025);
        let (mut replica, seed) = seeded(&text);
        let hide = op(1, 1, 2, set_undone(seed.id, true));
        replica.apply(&hide).unwrap();
        let revision = replica.head_revision();
        assert_eq!(replica.apply(&seed), Ok(ApplyOutcome::Duplicate));
        let conflict = TextOperation {
            edit: replace(&replica, 0..0, "other"),
            ..seed.clone()
        };
        assert_eq!(replica.apply(&conflict), Err(ApplyError::ConflictingOperation(seed.id)));
        assert_eq!(replica.head_revision(), revision);
        assert_eq!(replica.visible_len(), 0);
        replica.apply(&op(1, 2, 3, set_undone(seed.id, false))).unwrap();
        assert_eq!(replica.text(), text);
        for character in 0..2050 {
            assert_eq!(replica.element_at(character as usize),
                Some(ElementId { insertion: seed.id, character }));
        }
    }

    #[test]
    fn undo_replay_requires_matching_timestamp_flag_and_ordered_targets() {
        let (mut replica, seed) = seeded("a");
        let second = op(1, 1, 2, replace(&replica, 1..1, "b"));
        replica.apply(&second).unwrap();
        let undo = |timestamp, targets, undone| op(2, 1, timestamp, TextEdit::SetUndone { targets, undone });
        let targets = vec![seed.id, second.id];
        let original = undo(3, targets.clone(), true);
        replica.apply(&original).unwrap();
        let revision = replica.head_revision();
        assert_eq!(replica.apply(&original), Ok(ApplyOutcome::Duplicate));
        for altered in [
            undo(4, targets.clone(), true),
            undo(3, targets, false),
            undo(3, vec![second.id, seed.id], true),
            undo(3, vec![seed.id], true),
        ] {
            assert_eq!(replica.apply(&altered), Err(ApplyError::ConflictingOperation(original.id)));
        }
        assert_eq!(replica.head_revision(), revision);
        assert_eq!(replica.text(), "");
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
