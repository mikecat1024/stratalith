//! Local undo and redo history. The caller defines what constitutes one
//! entry and how applying it changes the edited state.

mod snapshot;
pub use snapshot::SnapshotHistory;

#[derive(Clone, Copy)]
pub enum HistoryCommand {
    Undo,
    Redo,
}

pub struct History<Entry> {
    undo: Vec<Entry>,
    redo: Vec<Entry>,
}

impl<Entry> Default for History<Entry> {
    fn default() -> Self {
        Self {
            undo: Vec::new(),
            redo: Vec::new(),
        }
    }
}

impl<Entry> History<Entry> {
    /// Records a committed edit and discards the redo branch. If a previous
    /// entry exists, `merge` can update it and return true to group the edits.
    /// On false it should leave the previous entry unchanged.
    ///
    /// ```
    /// use stratalith_history::{History, HistoryCommand};
    /// let mut history = History::default();
    /// history.record(vec!['a'], |_, _| false);
    ///
    /// history.record(vec!['b'], |group, edit| {
    ///     group.extend(edit);
    ///     true
    /// });
    ///
    /// history.try_apply(HistoryCommand::Undo, |group| {
    ///     assert_eq!(group, &['a', 'b']);
    ///     Ok::<_, ()>(())
    /// }).unwrap();
    /// ```
    pub fn record(&mut self, entry: Entry, merge: impl FnOnce(&mut Entry, &Entry) -> bool) {
        if !self.undo.last_mut().is_some_and(|last| merge(last, &entry)) {
            self.undo.push(entry);
        }
        self.redo.clear();
    }

    /// Moves an entry to the opposite stack only after `apply` succeeds.
    /// Returns false for an empty stack. The callback may exchange an entry
    /// with live state. A fallible callback must handle rollback of its own
    /// changes to both the entry and the live state before returning an error.
    ///
    /// ```
    /// use stratalith_history::{History, HistoryCommand};
    /// let mut history = History::default();
    /// history.record(1, |_, _| false);
    /// let mut current = 2;
    ///
    /// let changed = history.try_apply(HistoryCommand::Undo, |saved| {
    ///     std::mem::swap(saved, &mut current);
    ///     Ok::<_, ()>(())
    /// }).unwrap();
    ///
    /// assert!(changed);
    /// assert_eq!(current, 1);
    /// ```
    pub fn try_apply<E>(
        &mut self,
        command: HistoryCommand,
        apply: impl FnOnce(&mut Entry) -> Result<(), E>,
    ) -> Result<bool, E> {
        let (source, destination) = match command {
            HistoryCommand::Undo => (&mut self.undo, &mut self.redo),
            HistoryCommand::Redo => (&mut self.redo, &mut self.undo),
        };
        let Some(entry) = source.last_mut() else {
            return Ok(false);
        };
        apply(entry)?;
        destination.push(source.pop().expect("source contains the applied entry"));
        Ok(true)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn failed_undo_keeps_entry_available_for_retry() {
        let mut history = History::default();
        history.record(42, |_, _| false);

        let failed = history.try_apply(HistoryCommand::Undo, |_| Err("failed"));
        let redo = history.try_apply(HistoryCommand::Redo, |_| Ok::<_, ()>(()));
        let mut retried = None;
        let retry = history.try_apply(HistoryCommand::Undo, |entry| {
            retried = Some(*entry);
            Ok::<_, ()>(())
        });

        assert_eq!(failed, Err("failed"));
        assert_eq!(redo, Ok(false));
        assert_eq!(retry, Ok(true));
        assert_eq!(retried, Some(42));
    }
}
