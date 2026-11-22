use std::collections::BTreeMap;

/// Identifies one Unicode scalar within an insertion in a writer's update.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
#[cfg_attr(test, derive(Debug))]
pub(crate) struct ElementId {
    pub(crate) writer: [u8; 16],
    pub(crate) sequence: u64,
    pub(crate) operation: u32,
    pub(crate) character: u32,
}

#[derive(PartialEq)]
struct Element {
    // None is the fixed predecessor at the start of the paragraph.
    after: Option<ElementId>,
    clock: u64,
    value: char,
}

#[cfg_attr(test, derive(Debug, PartialEq))]
pub(crate) enum InsertError {
    MissingPredecessor(ElementId),
    ConflictingId(ElementId),
}

#[derive(Default)]
pub(crate) struct SharedText {
    elements: BTreeMap<ElementId, Element>,
}

impl SharedText {
    pub(crate) fn insert(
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

    pub(crate) fn text(&self) -> String {
        let mut children = BTreeMap::<_, Vec<_>>::new();
        for (&id, element) in &self.elements {
            children.entry(element.after).or_default().push(id);
        }
        for siblings in children.values_mut() {
            // Popping from the end visits the highest priority sibling first.
            siblings.sort_unstable_by_key(|id| {
                (
                    self.elements[id].clock,
                    id.writer,
                    id.character,
                    id.operation,
                    id.sequence,
                )
            });
        }
        let mut pending = children.remove(&None).unwrap_or_default();
        let mut text = String::new();
        while let Some(id) = pending.pop() {
            text.push(self.elements[&id].value);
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
            writer: [writer; 16],
            sequence: 1,
            operation: 0,
            character,
        }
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
