//! Replicated edits to a sequence of Unicode scalar values.
//! Resolve offsets on the originating replica, then deliver the same operation
//! to each peer. Undo and redo address the original operation by ID.

use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet, btree_map::Entry};
use std::fmt;
use std::ops::Range;

use stratalith_crdt::{LwwRegister, Rga};

/// An operation within one writer's numbered update. The writer UUID is
/// unique to a tab or process that issues updates.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct OperationId {
    pub writer: [u8; 16],
    pub sequence: u64,
    pub operation: u32,
}

/// The zero-based Unicode scalar index within an insertion.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ElementId {
    pub insertion: OperationId,
    pub character: u32,
}

impl ElementId {
    // At equal Lamport timestamps, siblings are ordered by
    // writer and scalar index. The remaining fields break ties within a writer.
    fn sibling_order(&self) -> ([u8; 16], u32, u32, u64) {
        (
            self.insertion.writer,
            self.character,
            self.insertion.operation,
            self.insertion.sequence,
        )
    }
}

impl Ord for ElementId {
    fn cmp(&self, other: &Self) -> Ordering {
        self.sibling_order().cmp(&other.sibling_order())
    }
}

impl PartialOrd for ElementId {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

/// Captures the insertion point and deletion IDs on the originating replica.
/// A replacement deletes only these IDs, even if a peer inserts into the range.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TextReplacementTarget {
    /// The element immediately before the insertion, or `None` at the start.
    pub insert_after: Option<ElementId>,
    pub delete_ids: Vec<ElementId>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum TextEdit {
    /// Use an empty `delete_ids` for an insertion and empty `text` for a deletion.
    Replace {
        target: TextReplacementTarget,
        text: String,
    },
    Undo(OperationId),
    Redo(OperationId),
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
            Self::MissingDependency(id) => write!(f, "waiting for text operation {id:?}"),
            Self::InvalidElement(id) => write!(f, "invalid text element {id:?}"),
            Self::ConflictingOperation(id) => write!(f, "conflicting text operation {id:?}"),
            Self::TooManyCharacters => f.write_str("character index exceeds u32::MAX"),
        }
    }
}

impl std::error::Error for ApplyError {}

#[derive(Debug, Eq, PartialEq)]
pub enum ApplyOutcome {
    Applied,
    Duplicate,
}

/// Retains the original insertions and individual deletion marks for selective
/// undo. A hidden element continues to anchor other writers' insertions.
#[derive(Default)]
pub struct ReplicatedText {
    sequence: Rga<ElementId, char>,
    deletions: BTreeMap<ElementId, BTreeSet<OperationId>>,
    active: BTreeMap<OperationId, LwwRegister<(u64, OperationId), bool>>,
    operations: BTreeMap<OperationId, TextOperation>,
}

impl ReplicatedText {
    /// Resolves a half-open range in visible Unicode scalars. Returns `None`
    /// for reversed ranges or endpoints beyond the last gap.
    ///
    /// ```
    /// use stratalith_core::collaboration::ReplicatedText;
    ///
    /// let replica = ReplicatedText::default();
    ///
    /// let target = replica.replacement_target(0..0).unwrap();
    ///
    /// assert_eq!(target.insert_after, None);
    /// assert!(target.delete_ids.is_empty());
    /// ```
    pub fn replacement_target(&self, range: Range<usize>) -> Option<TextReplacementTarget> {
        let len = range.end.checked_sub(range.start)?;
        let mut visible = self.visible().map(|(id, _)| id);
        let insert_after = match range.start {
            0 => None,
            start => Some(visible.nth(start - 1)?),
        };
        let delete_ids: Vec<_> = visible.take(len).collect();
        (delete_ids.len() == len).then_some(TextReplacementTarget {
            insert_after,
            delete_ids,
        })
    }

    /// ```
    /// use stratalith_core::collaboration::ReplicatedText;
    ///
    /// let replica = ReplicatedText::default();
    ///
    /// let visible = replica.text();
    ///
    /// assert_eq!(visible, "");
    /// ```
    pub fn text(&self) -> String {
        self.visible().map(|(_, value)| value).collect()
    }

    /// Applies an edit atomically on its originating replica or a peer. Reuse
    /// the original operation on retry. Undo and redo may precede their target.
    ///
    /// ```
    /// use stratalith_core::collaboration::{
    ///     ApplyOutcome, OperationId, ReplicatedText, TextEdit, TextOperation,
    /// };
    /// use stratalith_crdt::LamportClock;
    ///
    /// let mut clock = LamportClock::default();
    /// let mut alice = ReplicatedText::default();
    /// let mut bob = ReplicatedText::default();
    /// let op = TextOperation {
    ///     id: OperationId { writer: [1; 16], sequence: 1, operation: 0 },
    ///     timestamp: clock.tick().unwrap(),
    ///     edit: TextEdit::Replace {
    ///         target: alice.replacement_target(0..0).unwrap(),
    ///         text: "猫🌱".into(),
    ///     },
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
        if let Some(existing) = self.operations.get(&operation.id) {
            return if existing == operation {
                Ok(ApplyOutcome::Duplicate)
            } else {
                Err(ApplyError::ConflictingOperation(operation.id))
            };
        }
        match &operation.edit {
            TextEdit::Replace { target, text } => {
                self.replace(operation.id, operation.timestamp, target, text)?;
            }
            TextEdit::Undo(target) | TextEdit::Redo(target) => {
                let active = matches!(operation.edit, TextEdit::Redo(_));
                let write = LwwRegister::new((operation.timestamp, operation.id), active);
                match self.active.entry(*target) {
                    Entry::Vacant(entry) => {
                        entry.insert(write);
                    }
                    Entry::Occupied(mut entry) => {
                        entry
                            .get_mut()
                            .merge(write)
                            .map_err(|_| ApplyError::ConflictingOperation(operation.id))?;
                    }
                }
            }
        }
        self.operations.insert(operation.id, operation.clone());
        Ok(ApplyOutcome::Applied)
    }

    fn replace(
        &mut self,
        operation: OperationId,
        timestamp: u64,
        target: &TextReplacementTarget,
        text: &str,
    ) -> Result<(), ApplyError> {
        if text.chars().count().saturating_sub(1) > u32::MAX as usize {
            return Err(ApplyError::TooManyCharacters);
        }
        let mut after = target.insert_after.filter(|_| !text.is_empty());
        for &id in target.delete_ids.iter().chain(&after) {
            if self.sequence.contains(&id) {
                continue;
            }
            if id.insertion == operation || self.operations.contains_key(&id.insertion) {
                return Err(ApplyError::InvalidElement(id));
            }
            return Err(ApplyError::MissingDependency(id.insertion));
        }

        for (index, value) in text.chars().enumerate() {
            let id = ElementId {
                insertion: operation,
                character: index as u32,
            };
            self.sequence
                .insert(id, after, timestamp, value)
                .expect("fresh operation and an existing predecessor for every scalar");
            after = Some(id);
        }
        for &id in &target.delete_ids {
            self.deletions.entry(id).or_default().insert(operation);
        }
        Ok(())
    }

    fn is_active(&self, operation: OperationId) -> bool {
        self.active
            .get(&operation)
            .is_none_or(|register| *register.value())
    }

    fn visible(&self) -> impl Iterator<Item = (ElementId, char)> {
        self.sequence.iter().filter_map(|(&id, &value)| {
            let deleted = self
                .deletions
                .get(&id)
                .is_some_and(|marks| marks.iter().any(|&mark| self.is_active(mark)));
            (self.is_active(id.insertion) && !deleted).then_some((id, value))
        })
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

    fn replace(replica: &ReplicatedText, offsets: Range<usize>, text: &str) -> TextEdit {
        TextEdit::Replace {
            target: replica.replacement_target(offsets).unwrap(),
            text: text.into(),
        }
    }

    fn seeded(text: &str) -> (ReplicatedText, TextOperation) {
        let mut replica = ReplicatedText::default();
        let seed = op(0, 1, 1, replace(&replica, 0..0, text));
        replica.apply(&seed).unwrap();
        (replica, seed)
    }

    #[test]
    fn offline_edits_converge_after_exchange_and_selective_undo() {
        let (mut alice, seed) = seeded("ab");
        let mut bob = ReplicatedText::default();
        bob.apply(&seed).unwrap();
        let prefix = op(1, 1, 2, replace(&alice, 0..0, "x"));
        let suffix = op(2, 1, 2, replace(&bob, 2..2, "y"));
        let undo = op(1, 2, 3, TextEdit::Undo(prefix.id));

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
        assert_eq!(alice.replacement_target(2..3), bob.replacement_target(2..3));
    }

    #[test]
    fn undoing_a_replacement_preserves_a_concurrent_insertion_inside_its_range() {
        let (base, seed) = seeded("abc");
        let edit = op(1, 1, 2, replace(&base, 1..3, "猫🌱"));
        let concurrent = op(2, 1, 2, replace(&base, 2..2, "x"));
        let undo = op(1, 2, 3, TextEdit::Undo(edit.id));
        for delivery in [[&edit, &concurrent], [&concurrent, &edit]] {
            let mut replica = ReplicatedText::default();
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
        let undo = op(1, 2, 3, TextEdit::Undo(both.id));
        for delivery in [
            [&both, &second, &undo],
            [&undo, &second, &both],
            [&second, &both, &undo],
        ] {
            let mut replica = ReplicatedText::default();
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
            let undo = op(1, 2, 3, TextEdit::Undo(deletion.id));
            let redo = op(1, 3, redo_timestamp, TextEdit::Redo(deletion.id));
            for delivery in [
                [&undo, &redo, &deletion],
                [&redo, &deletion, &undo],
                [&deletion, &undo, &redo],
            ] {
                let mut replica = ReplicatedText::default();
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
        let hide = op(0, 2, 3, TextEdit::Undo(seed.id));

        replica.apply(&hide).unwrap();
        let gap = replica.replacement_target(1..1).unwrap();
        let additional = op(2, 1, 4, replace(&replica, 1..1, "x"));
        replica.apply(&additional).unwrap();

        assert_eq!(
            gap.insert_after,
            Some(ElementId {
                insertion: cat.id,
                character: 0
            })
        );
        assert!(gap.delete_ids.is_empty());
        assert_eq!(replica.text(), "猫x");
    }

    #[test]
    fn reversed_and_out_of_bounds_ranges_do_not_resolve_partial_targets() {
        let (replica, _) = seeded("猫");
        for (start, end) in [(1, 0), (0, 2), (2, 2)] {
            let offsets = start..end;

            let target = replica.replacement_target(offsets);

            assert!(target.is_none());
        }
    }

    #[test]
    fn missing_replacement_targets_leave_both_parts_pending_for_retry() {
        let (mut author, seed) = seeded("a");
        let tail = op(1, 1, 2, replace(&author, 1..1, "b"));
        author.apply(&tail).unwrap();
        let replacement = op(2, 1, 3, replace(&author, 0..2, "猫"));
        let mut peer = ReplicatedText::default();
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
        let mut peer = ReplicatedText::default();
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
        let target = TextReplacementTarget {
            insert_after: Some(missing),
            delete_ids: vec![],
        };
        let insertion = op(
            1,
            1,
            2,
            TextEdit::Replace {
                target,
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
            TextEdit::Undo(seed.id),
        ] {
            let mut replica = ReplicatedText::default();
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
