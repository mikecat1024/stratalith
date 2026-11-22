use std::collections::{BTreeMap, BTreeSet};
use std::ops::Range;

use crate::operation_state::{ConflictingOperationState, OperationState, OperationStates};
use crate::{ElementId, OperationId};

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
    EmptyText,
    TooManyCharacters,
}

#[derive(Debug)]
#[cfg_attr(test, derive(PartialEq))]
pub enum ReplaceError {
    MissingTarget(ElementId),
    Insertion(InsertError),
}

#[derive(Default)]
pub struct SharedText {
    elements: BTreeMap<ElementId, Element>,
    deletion_marks: BTreeMap<ElementId, BTreeSet<OperationId>>,
    operation_states: OperationStates,
}

pub struct ResolvedTextRange {
    /// The visible character immediately before the range, or None at the start.
    pub predecessor: Option<ElementId>,
    pub targets: Vec<ElementId>,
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

    /// Inserts a nonempty run as one operation. Character indices start at zero
    /// and count Unicode scalars. Replaying the operation requires the same
    /// predecessor, clock and text. An error leaves the sequence intact.
    ///
    /// ```
    /// use stratalith_crdt::{OperationId, SharedText};
    ///
    /// let insertion = OperationId { writer: [1; 16], sequence: 1, operation: 0 };
    /// let mut paragraph = SharedText::default();
    ///
    /// paragraph.insert_text(insertion, None, 1, "猫🌱").unwrap();
    ///
    /// assert_eq!(paragraph.text(), "猫🌱");
    /// ```
    pub fn insert_text(
        &mut self,
        insertion: OperationId,
        after: Option<ElementId>,
        clock: u64,
        text: &str,
    ) -> Result<(), InsertError> {
        if text.is_empty() {
            return Err(InsertError::EmptyText);
        }
        let id_at = |character| ElementId {
            insertion,
            character,
        };
        let mut existing = self.elements.range(id_at(0)..=id_at(u32::MAX)).peekable();
        let replay = existing.peek().is_some();
        let mut additions = Vec::new();
        let mut predecessor = after;
        for (index, value) in text.chars().enumerate() {
            let character = u32::try_from(index).map_err(|_| InsertError::TooManyCharacters)?;
            let id = id_at(character);
            let element = Element {
                after: predecessor,
                clock,
                value,
            };
            if replay {
                if existing.next() != Some((&id, &element)) {
                    return Err(InsertError::ConflictingId(id));
                }
            } else {
                additions.push((id, element));
            }
            predecessor = Some(id);
        }
        if let Some((&id, _)) = existing.next() {
            return Err(InsertError::ConflictingId(id));
        }
        if let Some(parent) = after
            && !self.elements.contains_key(&parent)
        {
            return Err(InsertError::MissingPredecessor(parent));
        }
        self.elements.extend(additions);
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
        self.check_targets(targets)?;
        self.mark_deleted(deletion, targets);
        Ok(())
    }

    fn check_targets(&self, targets: &[ElementId]) -> Result<(), ElementId> {
        for target in targets {
            if !self.elements.contains_key(target) {
                return Err(*target);
            }
        }
        Ok(())
    }

    fn mark_deleted(&mut self, deletion: OperationId, targets: &[ElementId]) {
        for target in targets {
            self.deletion_marks
                .entry(*target)
                .or_default()
                .insert(deletion);
        }
    }

    /// Applies a replacement to the IDs selected in the originating document version.
    /// Both the deletion marks and the inserted run belong to `operation`, so
    /// undoing it restores the range in one step. Errors leave both parts intact.
    /// Use a fresh operation ID for each distinct edit.
    ///
    /// ```
    /// use stratalith_crdt::{OperationId, SharedText};
    ///
    /// let initial = OperationId { writer: [1; 16], sequence: 1, operation: 0 };
    /// let edit = OperationId { sequence: 2, ..initial };
    /// let mut paragraph = SharedText::default();
    /// paragraph.insert_text(initial, None, 1, "abc").unwrap();
    /// let range = paragraph.resolve_range(1..2).unwrap();
    ///
    /// paragraph.replace_text(edit, &range, 2, "猫🌱").unwrap();
    ///
    /// assert_eq!(paragraph.text(), "a猫🌱c");
    /// ```
    pub fn replace_text(
        &mut self,
        operation: OperationId,
        range: &ResolvedTextRange,
        clock: u64,
        text: &str,
    ) -> Result<(), ReplaceError> {
        self.check_targets(&range.targets)
            .map_err(ReplaceError::MissingTarget)?;
        if !text.is_empty() {
            self.insert_text(operation, range.predecessor, clock, text)
                .map_err(ReplaceError::Insertion)?;
        }
        self.mark_deleted(operation, &range.targets);
        Ok(())
    }

    /// Applies Undo to an insertion or deletion, including one that has yet to arrive.
    /// Switches are ordered by logical clock and then operation ID.
    ///
    /// ```
    /// use stratalith_crdt::{ElementId, OperationId, SharedText};
    ///
    /// let insertion = OperationId { writer: [1; 16], sequence: 1, operation: 0 };
    /// let id = ElementId { insertion, character: 0 };
    /// let undo = OperationId { sequence: 2, ..insertion };
    /// let mut paragraph = SharedText::default();
    /// paragraph.insert(id, None, 1, '猫').unwrap();
    ///
    /// paragraph.undo(insertion, 2, undo).unwrap();
    ///
    /// assert_eq!(paragraph.text(), "");
    /// ```
    pub fn undo(
        &mut self,
        target: OperationId,
        clock: u64,
        switch: OperationId,
    ) -> Result<(), ConflictingOperationState> {
        self.operation_states
            .apply(target, clock, switch, OperationState::Undone)
    }

    /// Applies Redo to an insertion or deletion, including one that has yet to arrive.
    /// Switches are ordered by logical clock and then operation ID.
    ///
    /// ```
    /// use stratalith_crdt::{ElementId, OperationId, SharedText};
    ///
    /// let insertion = OperationId { writer: [1; 16], sequence: 1, operation: 0 };
    /// let id = ElementId { insertion, character: 0 };
    /// let undo = OperationId { sequence: 2, ..insertion };
    /// let mut paragraph = SharedText::default();
    /// paragraph.insert(id, None, 1, '猫').unwrap();
    /// paragraph.undo(id.insertion, 2, undo).unwrap();
    /// let redo = OperationId { sequence: 3, ..undo };
    ///
    /// paragraph.redo(insertion, 3, redo).unwrap();
    ///
    /// assert_eq!(paragraph.text(), "猫");
    /// ```
    pub fn redo(
        &mut self,
        target: OperationId,
        clock: u64,
        switch: OperationId,
    ) -> Result<(), ConflictingOperationState> {
        self.operation_states
            .apply(target, clock, switch, OperationState::Active)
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
        self.visible_ids()
            .map(|id| self.elements[&id].value)
            .collect()
    }

    /// Resolves an ordered, half-open range in visible Unicode scalar offsets.
    /// An empty range resolves an insertion gap. Reversed or out-of-bounds
    /// endpoints return None.
    ///
    /// ```
    /// use stratalith_crdt::{ElementId, OperationId, SharedText};
    ///
    /// let insertion = OperationId { writer: [1; 16], sequence: 1, operation: 0 };
    /// let cat = ElementId { insertion, character: 0 };
    /// let leaf = ElementId { insertion, character: 1 };
    /// let mut text = SharedText::default();
    /// text.insert(cat, None, 1, '猫').unwrap();
    /// text.insert(leaf, Some(cat), 1, '🌱').unwrap();
    ///
    /// let range = text.resolve_range(1..2).unwrap();
    ///
    /// assert_eq!(range.predecessor, Some(cat));
    /// assert_eq!(range.targets, [leaf]);
    /// ```
    pub fn resolve_range(&self, range: Range<usize>) -> Option<ResolvedTextRange> {
        let len = range.end.checked_sub(range.start)?;
        let mut visible = self.visible_ids();
        let predecessor = match range.start {
            0 => None,
            start => Some(visible.nth(start - 1)?),
        };
        let targets: Vec<_> = visible.take(len).collect();
        (targets.len() == len).then_some(ResolvedTextRange {
            predecessor,
            targets,
        })
    }

    fn visible_ids(&self) -> impl Iterator<Item = ElementId> + '_ {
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
        std::iter::from_fn(move || {
            loop {
                let id = pending.pop()?;
                if let Some(descendants) = children.remove(&Some(id)) {
                    pending.extend(descendants);
                }
                let deleted = self.deletion_marks.get(&id).is_some_and(|marks| {
                    marks
                        .iter()
                        .any(|mark| self.operation_states.is_active(*mark))
                });
                if self.operation_states.is_active(id.insertion) && !deleted {
                    return Some(id);
                }
            }
        })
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
    fn undoing_a_replacement_preserves_a_concurrent_insertion_inside_its_range() {
        let mut paragraph = SharedText::default();
        paragraph.insert_text(operation(1), None, 1, "abc").unwrap();
        let range = paragraph.resolve_range(1..3).unwrap();
        paragraph
            .insert_text(operation(3), Some(id(1, 1)), 2, "x")
            .unwrap();
        paragraph
            .replace_text(operation(2), &range, 2, "猫")
            .unwrap();
        let replaced = paragraph.text();
        let undo = OperationId {
            sequence: 2,
            ..operation(2)
        };

        paragraph.undo(operation(2), 3, undo).unwrap();

        assert_eq!(replaced, "a猫x");
        assert_eq!(paragraph.text(), "abxc");
    }

    #[test]
    fn replacement_with_missing_target_leaves_no_inserted_run() {
        let mut paragraph = SharedText::default();
        paragraph.insert_text(operation(1), None, 1, "ab").unwrap();
        let range = ResolvedTextRange {
            predecessor: None,
            targets: vec![id(1, 0), id(9, 0)],
        };

        let result = paragraph.replace_text(operation(2), &range, 2, "猫");

        assert_eq!(result, Err(ReplaceError::MissingTarget(id(9, 0))));
        assert_eq!(paragraph.text(), "ab");
    }

    #[test]
    fn replacement_with_conflicting_insertion_leaves_targets_visible() {
        let mut paragraph = SharedText::default();
        paragraph.insert_text(operation(1), None, 1, "ab").unwrap();
        let range = paragraph.resolve_range(0..1).unwrap();

        let result = paragraph.replace_text(operation(1), &range, 2, "猫");

        assert_eq!(
            result,
            Err(ReplaceError::Insertion(InsertError::ConflictingId(id(
                1, 0
            ))))
        );
        assert_eq!(paragraph.text(), "ab");
    }

    #[test]
    fn inserting_and_replaying_a_run_assigns_one_id_per_scalar() {
        let mut text = SharedText::default();
        text.insert_text(operation(1), None, 1, "ab").unwrap();

        for _ in 0..2 {
            text.insert_text(operation(2), Some(id(1, 0)), 2, "猫🌱")
                .unwrap();
        }

        assert_eq!(text.text(), "a猫🌱b");
        assert_eq!(
            text.resolve_range(1..3).unwrap().targets,
            [id(2, 0), id(2, 1)]
        );
    }

    #[test]
    fn conflicting_run_replays_preserve_the_original_text() {
        for (replay, conflict) in [("猫", 1), ("猫b", 1), ("猫🌱x", 2)] {
            let mut text = SharedText::default();
            text.insert_text(operation(1), None, 1, "猫🌱").unwrap();

            let result = text.insert_text(operation(1), None, 1, replay);

            assert_eq!(result, Err(InsertError::ConflictingId(id(1, conflict))));
            assert_eq!(text.text(), "猫🌱");
        }
    }

    #[test]
    fn missing_run_predecessor_allows_retry_after_it_arrives() {
        let mut text = SharedText::default();
        let predecessor = id(1, 0);

        let pending = text.insert_text(operation(2), Some(predecessor), 2, "猫🌱");
        let before_retry = text.text();
        text.insert_text(operation(1), None, 1, "a").unwrap();
        text.insert_text(operation(2), Some(predecessor), 2, "猫🌱")
            .unwrap();

        assert_eq!(pending, Err(InsertError::MissingPredecessor(predecessor)));
        assert_eq!(before_retry, "");
        assert_eq!(text.text(), "a猫🌱");
    }

    #[test]
    fn ranges_use_visible_order_through_hidden_predecessors() {
        let mut text = SharedText::default();
        let a = id(1, 0);
        let b = id(1, 1);
        let cat = id(2, 0);
        text.insert(a, None, 1, 'a').unwrap();
        text.insert(b, Some(a), 1, 'b').unwrap();
        text.insert(cat, Some(a), 2, '猫').unwrap();
        text.delete(operation(3), &[a]).unwrap();

        for (offsets, predecessor, targets) in [
            (0..0, None, vec![]),
            (0..2, None, vec![cat, b]),
            (1..2, Some(cat), vec![b]),
            (2..2, Some(b), vec![]),
        ] {
            let resolved = text.resolve_range(offsets).unwrap();

            assert_eq!(resolved.predecessor, predecessor);
            assert_eq!(resolved.targets, targets);
        }
    }

    #[test]
    fn invalid_ranges_do_not_resolve_partial_targets() {
        let mut text = SharedText::default();
        text.insert(id(1, 0), None, 1, '🌱').unwrap();
        for (start, end) in [(1, 0), (0, 2), (2, 2)] {
            let range = start..end;

            let resolved = text.resolve_range(range);

            assert!(resolved.is_none());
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

        paragraph.undo(operation(2), 3, undo).unwrap();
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
            let earlier = (undo_clock, undo, OperationState::Undone);
            let later = (redo_clock, redo, OperationState::Active);
            for delivery in [[earlier, later, later], [later, earlier, earlier]] {
                let mut paragraph = SharedText::default();
                let a = id(1, 0);
                paragraph.insert(a, None, 1, 'a').unwrap();
                paragraph.delete(deletion, &[a]).unwrap();

                for (clock, switch, state) in delivery {
                    match state {
                        OperationState::Active => paragraph.redo(deletion, clock, switch),
                        OperationState::Undone => paragraph.undo(deletion, clock, switch),
                    }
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
        paragraph.undo(deletion, 3, undo).unwrap();

        paragraph.delete(deletion, &[a]).unwrap();

        assert_eq!(paragraph.text(), "a");
    }

    #[test]
    fn undoing_an_insertion_keeps_another_writers_descendant_visible() {
        let mut paragraph = SharedText::default();
        let a = id(1, 0);
        paragraph.insert(a, None, 1, 'a').unwrap();
        paragraph.insert(id(1, 1), Some(a), 1, 'b').unwrap();
        paragraph.insert(id(2, 0), Some(a), 2, '猫').unwrap();
        let undo = OperationId {
            sequence: 2,
            ..a.insertion
        };

        paragraph.undo(a.insertion, 3, undo).unwrap();

        assert_eq!(paragraph.text(), "猫");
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
