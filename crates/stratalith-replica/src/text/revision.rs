use super::{ElementId, ElementSpan, OperationId, TextEdit, TextOperation, TextState, union::Run};
use crate::undo::UndoneGroups;
use std::{collections::BTreeSet, ops::Range};

/// One replacement in the base revision's Unicode scalar coordinates.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TextSplice {
    pub range: Range<usize>,
    pub insert: String,
}

/// A read-only view onto one revision and the head at the time of the query.
/// All views share the union string. Revisions select which runs are visible.
pub struct TextRevision<'a> {
    state: &'a TextState,
    // None uses the current materialized state. For a past revision an edit
    // must have been both observed and active in that exact prefix.
    active_at_base: Option<BTreeSet<OperationId>>,
}

impl<'a> TextRevision<'a> {
    pub(super) fn head(state: &'a TextState) -> Self {
        Self {
            state,
            active_at_base: None,
        }
    }

    pub(super) fn at(state: &'a TextState, records: &[TextOperation]) -> Self {
        let mut undone = UndoneGroups::default();
        for operation in records {
            operation
                .update_undo_groups(&mut undone)
                .expect("committed operations have consistent undo timestamps");
        }
        let active = records
            .iter()
            .filter(|op| matches!(op.edit, TextEdit::Replace { .. }) && !undone.is_undone(&op.id))
            .map(|op| op.id)
            .collect();
        Self {
            state,
            active_at_base: Some(active),
        }
    }

    fn is_visible(&self, run: &Run) -> bool {
        run.visible(|op| match &self.active_at_base {
            Some(active) => active.contains(op),
            None => !self.state.undone_groups.is_undone(op),
        })
    }

    fn visible(&self) -> impl Iterator<Item = &Run> {
        self.state
            .union
            .ordered()
            .filter(|run| self.is_visible(run))
    }

    /// Returns the text as seen at the saved revision, including the effects
    /// of undo and redo updates accepted by then.
    ///
    /// ```
    /// use stratalith_replica::text::TextReplica;
    /// let replica = TextReplica::default();
    /// let view = replica.at_revision(&replica.head_revision()).unwrap();
    ///
    /// let text = view.text();
    ///
    /// assert_eq!(text, "");
    /// ```
    pub fn text(&self) -> String {
        self.visible().map(|run| run.text.as_str()).collect()
    }

    /// Prepares a compact edit against this revision. Only scalars visible in
    /// the given base range are included in its deletion subset. Reversed or
    /// out-of-bounds ranges return `None`.
    ///
    /// ```
    /// use stratalith_replica::text::{TextReplica, TextEdit};
    /// let replica = TextReplica::default();
    /// let base = replica.at_revision(&replica.head_revision()).unwrap();
    ///
    /// let edit = base.prepare_replace(0..0, "hello".into());
    ///
    /// assert!(matches!(edit, Some(TextEdit::Replace { insert_after: None, .. })));
    /// ```
    pub fn prepare_replace(&self, range: Range<usize>, text: String) -> Option<TextEdit> {
        let (insert_after, deletes) = self.target(range)?;
        Some(TextEdit::Replace {
            insert_after,
            deletes,
            text,
        })
    }

    fn target(&self, range: Range<usize>) -> Option<(Option<ElementId>, Vec<ElementSpan>)> {
        if self.active_at_base.is_none() {
            let spans = self.state.union.head_spans(range.clone())?;
            let after = range
                .start
                .checked_sub(1)
                .and_then(|n| self.state.union.visible_at(n));
            return Some((after, spans));
        }
        if range.start > range.end {
            return None;
        }
        let mut after = None;
        let mut spans = Vec::new();
        let mut start = 0;
        for run in self.visible() {
            if start >= range.end {
                break;
            }
            let end = start + run.len;
            if start < range.start && range.start <= end {
                after = Some(run.id_at(range.start - start - 1));
            }
            let from = range.start.max(start);
            let to = range.end.min(end);
            if from < to {
                ElementSpan::push(
                    &mut spans,
                    run.id_at(from - start),
                    run.id_at(to - start - 1).character,
                );
            }
            start = end;
        }
        (start >= range.end).then_some((after, spans))
    }

    /// Replacements from this revision to the head, in ascending, disjoint
    /// base ranges. Apply right to left when updating a mutable buffer.
    /// Surviving element IDs delimit unchanged runs, even around repeated text.
    ///
    /// ```
    /// use stratalith_replica::text::{OperationId, TextReplica, TextOperation, TextSplice};
    /// let mut replica = TextReplica::default();
    /// let base = replica.head_revision();
    /// replica.apply(&TextOperation {
    ///     id: OperationId { writer: [1; 16], sequence: 1, operation: 0 },
    ///     timestamp: 1,
    ///     edit: replica.prepare_replace(0..0, "猫".into()).unwrap(),
    /// }).unwrap();
    ///
    /// let delta = replica.at_revision(&base).unwrap().delta_to_head();
    ///
    /// assert_eq!(delta, [TextSplice { range: 0..0, insert: "猫".into() }]);
    /// ```
    pub fn delta_to_head(&self) -> Vec<TextSplice> {
        let Some(base) = &self.active_at_base else {
            return Vec::new();
        };
        let mut splices = Vec::new();
        let mut pending = None;
        let mut offset = 0;
        for run in self.state.union.ordered() {
            let before = run.visible(|op| base.contains(op));
            let after = run.visible(|op| !self.state.undone_groups.is_undone(op));
            match (before, after) {
                (true, true) => splices.extend(pending.take()),
                (false, false) => {}
                _ => {
                    let splice = pending.get_or_insert_with(|| TextSplice {
                        range: offset..offset,
                        insert: String::new(),
                    });
                    if before {
                        splice.range.end += run.len;
                    } else {
                        splice.insert.push_str(&run.text);
                    }
                }
            }
            if before {
                offset += run.len;
            }
        }
        splices.extend(pending);
        splices
    }
}
