//! Local history ordered by [undo group](https://xi-editor.io/docs/crdt-details.html).
//! One group is applied per undo or redo. Callers choose its representation:
//! for example a group of operation IDs, or the state needed to reverse a batch.

#[derive(Clone, Copy)]
pub enum HistoryCommand {
    Undo,
    Redo,
}

pub struct UndoHistory<Group> {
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
    /// Starts an undo group for a committed edit, discarding the redo branch.
    ///
    /// ```
    /// use stratalith_history::UndoHistory;
    /// let mut history = UndoHistory::default();
    ///
    /// history.record(vec![10]);
    ///
    /// assert_eq!(history.open_group_mut().unwrap(), &[10]);
    /// ```
    pub fn record(&mut self, group: Group) {
        self.groups.truncate(self.applied);
        self.groups.push(group);
        self.applied = self.groups.len();
        self.group_open = true;
    }

    /// Further edits may extend the most recently recorded group until it is
    /// closed explicitly or a successful undo or redo closes it.
    ///
    /// ```
    /// use stratalith_history::UndoHistory;
    /// let mut history = UndoHistory::default();
    /// history.record(vec![10]);
    ///
    /// history.open_group_mut().unwrap().push(11);
    ///
    /// assert_eq!(history.open_group_mut().unwrap(), &[10, 11]);
    /// ```
    pub fn open_group_mut(&mut self) -> Option<&mut Group> {
        if self.group_open {
            self.groups.last_mut()
        } else {
            None
        }
    }

    /// Finishes grouping without adding or undoing an edit.
    ///
    /// ```
    /// use stratalith_history::UndoHistory;
    /// let mut history = UndoHistory::default();
    /// history.record(10);
    ///
    /// history.close_group();
    ///
    /// assert!(history.open_group_mut().is_none());
    /// ```
    pub fn close_group(&mut self) {
        self.group_open = false;
    }

    /// Returns false when there is no target. On error the history boundary
    /// stays in place. The caller is responsible for any callback side effects.
    ///
    /// ```
    /// use stratalith_history::{HistoryCommand, UndoHistory};
    /// let mut history = UndoHistory::default();
    /// history.record(vec![10, 11]);
    /// let mut undone = Vec::new();
    ///
    /// let changed = history.try_apply(HistoryCommand::Undo, |group| {
    ///     undone.extend_from_slice(group);
    ///     Ok::<_, ()>(())
    /// }).unwrap();
    ///
    /// assert!(changed);
    /// assert_eq!(undone, [10, 11]);
    /// ```
    pub fn try_apply<E>(
        &mut self,
        command: HistoryCommand,
        apply: impl FnOnce(&mut Group) -> Result<(), E>,
    ) -> Result<bool, E> {
        let target = match command {
            HistoryCommand::Undo => self.groups[..self.applied].last_mut(),
            HistoryCommand::Redo => self.groups[self.applied..].first_mut(),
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
