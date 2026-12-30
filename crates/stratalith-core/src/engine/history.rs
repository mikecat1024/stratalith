//! Local history ordered by [undo group](https://xi-editor.io/docs/crdt-details.html).
//! Discarding a redo branch here leaves the replica's operation log intact.

#[derive(Clone, Copy)]
pub(in crate::engine) enum HistoryCommand {
    Undo,
    Redo,
}

pub(in crate::engine) struct UndoHistory<Group> {
    groups: Vec<Group>,
    // Groups before this boundary are applied; groups after it can be redone.
    applied: usize,
    group_open: bool,
}

impl<Group> Default for UndoHistory<Group> {
    fn default() -> Self {
        Self {
            groups: Vec::new(),
            applied: 0,
            group_open: false,
        }
    }
}

impl<Group> UndoHistory<Group> {
    pub(in crate::engine) fn groups(&self) -> &[Group] {
        &self.groups
    }
    pub(in crate::engine) fn applied(&self) -> usize {
        self.applied
    }
    pub(in crate::engine) fn restore(groups: Vec<Group>, applied: usize) -> Option<Self> {
        (applied <= groups.len()).then_some(Self {
            group_open: applied > 0 && applied == groups.len(),
            groups,
            applied,
        })
    }

    /// Starts an undo group for a committed edit, discarding the redo branch.
    pub(in crate::engine) fn record(&mut self, group: Group) {
        self.groups.truncate(self.applied);
        self.groups.push(group);
        self.applied = self.groups.len();
        self.group_open = true;
    }

    /// Further edits may extend the most recently recorded group until it is
    /// closed explicitly or a successful undo or redo closes it.
    pub(in crate::engine) fn open_group_mut(&mut self) -> Option<&mut Group> {
        if self.group_open {
            self.groups.last_mut()
        } else {
            None
        }
    }

    #[cfg(feature = "collaboration")]
    pub(in crate::engine) fn group_open(&self) -> bool {
        self.group_open
    }

    #[cfg(feature = "collaboration")]
    pub(in crate::engine) fn restore_group_open(&mut self, open: bool) {
        self.group_open = open;
    }

    /// Finishes grouping without adding or undoing an edit.
    pub(in crate::engine) fn close_group(&mut self) {
        self.group_open = false;
    }

    /// Returns false when there is no target. On error the history boundary
    /// stays in place. The caller is responsible for any callback side effects.
    pub(in crate::engine) fn try_apply<E>(
        &mut self,
        command: HistoryCommand,
        apply: impl FnOnce(&Group) -> Result<(), E>,
    ) -> Result<bool, E> {
        let target = match command {
            HistoryCommand::Undo => self.groups[..self.applied].last(),
            HistoryCommand::Redo => self.groups[self.applied..].first(),
        };
        let Some(group) = target else {
            return Ok(false);
        };
        apply(group)?;
        match command {
            HistoryCommand::Undo => self.applied -= 1,
            HistoryCommand::Redo => self.applied += 1,
        }
        self.close_group();
        Ok(true)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn undo_visits_all_edits_added_to_the_open_group() {
        let mut history = UndoHistory::default();
        history.record(vec![10]);
        history.open_group_mut().unwrap().push(11);
        let mut undone = Vec::new();

        let changed = history.try_apply(HistoryCommand::Undo, |group| {
            undone.extend_from_slice(group);
            Ok::<_, ()>(())
        });

        assert_eq!(changed, Ok(true));
        assert_eq!(undone, [10, 11]);
        assert!(history.open_group_mut().is_none());
    }

    #[test]
    fn closing_a_group_prevents_further_edits_to_it() {
        let mut history = UndoHistory::default();
        history.record(10);

        history.close_group();

        assert!(history.open_group_mut().is_none());
    }

    #[test]
    fn failed_undo_keeps_the_same_group_open_for_retry() {
        let mut history = UndoHistory::default();
        history.record(42);

        let failed = history.try_apply(HistoryCommand::Undo, |_| Err("failed"));

        assert_eq!(failed, Err("failed"));
        assert_eq!(history.open_group_mut().copied(), Some(42));
    }

    #[test]
    fn recording_after_undo_replaces_the_redo_branch() {
        let mut history = UndoHistory::default();
        history.record(1);
        history.record(2);
        history
            .try_apply(HistoryCommand::Undo, |_| Ok::<_, ()>(()))
            .unwrap();

        history.record(3);
        let redo = history.try_apply(HistoryCommand::Redo, |_| Ok::<_, ()>(()));

        assert_eq!(redo, Ok(false));
    }
}
