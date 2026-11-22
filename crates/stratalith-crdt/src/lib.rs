use std::collections::{BTreeMap, BTreeSet};

/// Identifies an operation within a writer's update.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct OperationId {
    pub writer: [u8; 16],
    pub sequence: u64,
    pub operation: u32,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct ElementId {
    pub insertion: OperationId,
    pub character: u32,
}

#[derive(PartialEq)]
struct Element {
    // None is the fixed predecessor at the start of the paragraph.
    after: Option<ElementId>,
    clock: u64,
    value: char,
}

#[derive(Debug)]
#[cfg_attr(test, derive(PartialEq))]
pub enum InsertError {
    MissingPredecessor(ElementId),
    ConflictingId(ElementId),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DeletionState {
    Active,
    Undone,
}

#[derive(Debug)]
pub struct ConflictingDeletionState;

struct DeletionSwitch {
    version: (u64, OperationId),
    state: DeletionState,
}

#[derive(Default)]
pub struct SharedText {
    elements: BTreeMap<ElementId, Element>,
    deletion_marks: BTreeMap<ElementId, BTreeSet<OperationId>>,
    // Only deletions with an Undo or Redo have an entry. Keep the version even
    // after Redo so an older Undo cannot hide the deletion mark again.
    deletion_states: BTreeMap<OperationId, DeletionSwitch>,
}

impl SharedText {
    /// Replaying an identical insertion leaves the sequence unchanged.
    ///
    /// ```
    /// use stratalith_crdt::{ElementId, OperationId, SharedText};
    ///
    /// let operation = OperationId { writer: [1; 16], sequence: 1, operation: 0 };
    /// let id = ElementId { insertion: operation, character: 0 };
    /// let mut text = SharedText::default();
    ///
    /// text.insert(id, None, 1, '猫').unwrap();
    /// text.insert(id, None, 1, '猫').unwrap();
    ///
    /// assert_eq!(text.text(), "猫");
    /// ```
    pub fn insert(
        &mut self,
        id: ElementId,
        after: Option<ElementId>,
        clock: u64,
        value: char,
    ) -> Result<(), InsertError> {
        let element = Element {
            after,
            clock,
            value,
        };
        if let Some(existing) = self.elements.get(&id) {
            return if *existing == element {
                Ok(())
            } else {
                Err(InsertError::ConflictingId(id))
            };
        }
        if let Some(parent) = after
            && !self.elements.contains_key(&parent)
        {
            return Err(InsertError::MissingPredecessor(parent));
        }
        self.elements.insert(id, element);
        Ok(())
    }

    /// An unknown target leaves the whole deletion pending for the caller to retry.
    ///
    /// ```
    /// use stratalith_crdt::{ElementId, OperationId, SharedText};
    ///
    /// let operation = OperationId { writer: [1; 16], sequence: 1, operation: 0 };
    /// let id = ElementId { insertion: operation, character: 0 };
    /// let mut text = SharedText::default();
    /// text.insert(id, None, 1, '猫').unwrap();
    /// let deletion = OperationId { sequence: 2, ..operation };
    ///
    /// text.delete(deletion, &[id]).unwrap();
    ///
    /// assert!(text.text().is_empty());
    /// ```
    pub fn delete(
        &mut self,
        deletion: OperationId,
        targets: &[ElementId],
    ) -> Result<(), ElementId> {
        for target in targets {
            if !self.elements.contains_key(target) {
                return Err(*target);
            }
        }
        for target in targets {
            self.deletion_marks
                .entry(*target)
                .or_default()
                .insert(deletion);
        }
        Ok(())
    }

    /// The latest switch for a deletion wins, ordered by clock and operation ID.
    /// A switch received before the deletion also applies when its marks arrive.
    /// Conflicting states for the same current version leave the state intact.
    ///
    /// ```
    /// use stratalith_crdt::{DeletionState, ElementId, OperationId, SharedText};
    ///
    /// let insertion = OperationId { writer: [1; 16], sequence: 1, operation: 0 };
    /// let id = ElementId { insertion, character: 0 };
    /// let deletion = OperationId { sequence: 2, ..insertion };
    /// let undo = OperationId { sequence: 3, ..insertion };
    /// let mut paragraph = SharedText::default();
    /// paragraph.insert(id, None, 1, '猫').unwrap();
    /// paragraph.delete(deletion, &[id]).unwrap();
    ///
    /// paragraph.set_deletion_state(deletion, 3, undo, DeletionState::Undone).unwrap();
    ///
    /// assert_eq!(paragraph.text(), "猫");
    /// ```
    pub fn set_deletion_state(
        &mut self,
        deletion: OperationId,
        clock: u64,
        switch: OperationId,
        state: DeletionState,
    ) -> Result<(), ConflictingDeletionState> {
        let version = (clock, switch);
        if let Some(current) = self.deletion_states.get(&deletion) {
            if version == current.version && state != current.state {
                return Err(ConflictingDeletionState);
            }
            if version <= current.version {
                return Ok(());
            }
        }
        self.deletion_states
            .insert(deletion, DeletionSwitch { version, state });
        Ok(())
    }

    /// ```
    /// use stratalith_crdt::SharedText;
    ///
    /// let sequence = SharedText::default();
    ///
    /// let visible = sequence.text();
    ///
    /// assert_eq!(visible, "");
    /// ```
    pub fn text(&self) -> String {
        let mut children = BTreeMap::<_, Vec<_>>::new();
        for (&id, element) in &self.elements {
            children.entry(element.after).or_default().push(id);
        }
        for siblings in children.values_mut() {
            // Popping from the end visits the highest priority sibling first.
            siblings.sort_unstable_by_key(|id| {
                (
                    self.elements[id].clock,
                    id.insertion.writer,
                    id.character,
                    id.insertion.operation,
                    id.insertion.sequence,
                )
            });
        }
        let mut pending = children.remove(&None).unwrap_or_default();
        let mut text = String::new();
        while let Some(id) = pending.pop() {
            let deleted = self.deletion_marks.get(&id).is_some_and(|marks| {
                marks.iter().any(|mark| {
                    self.deletion_states
                        .get(mark)
                        .is_none_or(|switch| switch.state == DeletionState::Active)
                })
            });
            if !deleted {
                text.push(self.elements[&id].value);
            }
            if let Some(descendants) = children.remove(&Some(id)) {
                pending.extend(descendants);
            }
        }
        text
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn id(writer: u8, character: u32) -> ElementId {
        ElementId {
            insertion: operation(writer),
            character,
        }
    }

    fn operation(writer: u8) -> OperationId {
        OperationId {
            writer: [writer; 16],
            sequence: 1,
            operation: 0,
        }
    }

    #[test]
    fn undoing_one_deletion_preserves_the_other_writers_mark() {
        let mut paragraph = SharedText::default();
        let a = id(1, 0);
        let b = id(1, 1);
        paragraph.insert(a, None, 1, 'a').unwrap();
        paragraph.insert(b, Some(a), 1, 'b').unwrap();
        paragraph.delete(operation(2), &[a, b]).unwrap();
        paragraph.delete(operation(3), &[b]).unwrap();
        let undo = OperationId {
            sequence: 2,
            ..operation(2)
        };

        paragraph
            .set_deletion_state(operation(2), 3, undo, DeletionState::Undone)
            .unwrap();
        paragraph.delete(operation(2), &[a, b]).unwrap();

        assert_eq!(paragraph.text(), "a");
    }

    #[test]
    fn newer_redo_wins_even_when_undo_arrives_last() {
        let deletion = operation(2);
        let undo = OperationId {
            sequence: 2,
            ..deletion
        };
        let redo = OperationId {
            sequence: 3,
            ..deletion
        };
        for (undo_clock, redo_clock) in [(3, 4), (4, 4)] {
            let earlier = (undo_clock, undo, DeletionState::Undone);
            let later = (redo_clock, redo, DeletionState::Active);
            for delivery in [[earlier, later, later], [later, earlier, earlier]] {
                let mut paragraph = SharedText::default();
                let a = id(1, 0);
                paragraph.insert(a, None, 1, 'a').unwrap();
                paragraph.delete(deletion, &[a]).unwrap();

                for (clock, switch, state) in delivery {
                    paragraph
                        .set_deletion_state(deletion, clock, switch, state)
                        .unwrap();
                }

                assert_eq!(paragraph.text(), "");
            }
        }
    }

    #[test]
    fn a_deletion_arriving_after_its_undo_is_inactive() {
        let mut paragraph = SharedText::default();
        let a = id(1, 0);
        let deletion = operation(2);
        let undo = OperationId {
            sequence: 2,
            ..deletion
        };
        paragraph.insert(a, None, 1, 'a').unwrap();
        paragraph
            .set_deletion_state(deletion, 3, undo, DeletionState::Undone)
            .unwrap();

        paragraph.delete(deletion, &[a]).unwrap();

        assert_eq!(paragraph.text(), "a");
    }

    #[test]
    fn overlapping_deletions_keep_each_operations_mark_once() {
        let mut paragraph = SharedText::default();
        let target = id(1, 0);
        paragraph.insert(target, None, 1, '猫').unwrap();

        for deletion in [operation(2), operation(3), operation(2)] {
            paragraph.delete(deletion, &[target]).unwrap();
        }

        assert_eq!(paragraph.text(), "");
        assert_eq!(
            paragraph.deletion_marks[&target],
            BTreeSet::from([operation(2), operation(3)])
        );
    }

    #[test]
    fn insertion_after_a_deleted_character_keeps_its_place() {
        let mut paragraph = SharedText::default();
        let a = id(1, 0);
        paragraph.insert(a, None, 1, 'a').unwrap();
        paragraph.insert(id(1, 1), Some(a), 1, 'b').unwrap();
        paragraph.delete(operation(2), &[a]).unwrap();

        paragraph.insert(id(3, 0), Some(a), 2, '猫').unwrap();

        assert_eq!(paragraph.text(), "猫b");
    }

    #[test]
    fn missing_deletion_target_preserves_the_whole_range() {
        let mut paragraph = SharedText::default();
        let a = id(1, 0);
        let missing = id(1, 1);
        paragraph.insert(a, None, 1, 'a').unwrap();

        let result = paragraph.delete(operation(2), &[a, missing]);

        assert_eq!(result, Err(missing));
        assert_eq!(paragraph.text(), "a");
    }

    #[test]
    fn concurrent_insertions_keep_the_same_order_and_each_writers_continuation() {
        let a = (id(1, 0), None, 2, '猫');
        let tail = (id(1, 1), Some(a.0), 2, '🌱');
        let b = (id(2, 0), None, 2, '犬');
        let later = (id(0, 0), None, 3, '先');
        for delivery in [
            [a, tail, b, later],
            [later, b, a, tail],
            [a, b, later, tail],
        ] {
            let mut paragraph = SharedText::default();

            for (id, after, clock, value) in delivery {
                paragraph.insert(id, after, clock, value).unwrap();
            }

            assert_eq!(paragraph.text(), "先犬猫🌱");
        }
    }

    #[test]
    fn replaying_a_character_is_idempotent() {
        let mut paragraph = SharedText::default();
        paragraph.insert(id(1, 0), None, 1, 'a').unwrap();

        let replay = paragraph.insert(id(1, 0), None, 1, 'a');

        assert_eq!(replay, Ok(()));
        assert_eq!(paragraph.text(), "a");
    }

    #[test]
    fn conflicting_identity_preserves_the_original_character() {
        let mut paragraph = SharedText::default();
        paragraph.insert(id(1, 0), None, 1, 'a').unwrap();

        let conflict = paragraph.insert(id(1, 0), None, 1, 'b');

        assert_eq!(conflict, Err(InsertError::ConflictingId(id(1, 0))));
        assert_eq!(paragraph.text(), "a");
    }

    #[test]
    fn missing_predecessor_keeps_the_sequence_unchanged() {
        let mut paragraph = SharedText::default();

        let result = paragraph.insert(id(1, 1), Some(id(1, 0)), 1, 'b');

        assert_eq!(result, Err(InsertError::MissingPredecessor(id(1, 0))));
        assert_eq!(paragraph.text(), "");
    }
}
