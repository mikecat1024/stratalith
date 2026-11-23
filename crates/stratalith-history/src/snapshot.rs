use crate::{History, HistoryCommand};
use std::{convert::Infallible, time::Duration};

pub struct SnapshotHistory<State, Position> {
    entries: History<HistoryEntry<State, Position>>,
    group_delay: Duration,
    last_grouped_at: Option<Duration>,
}

// Only the inactive state is stored. Undo and redo exchange it with the live one.
struct HistoryEntry<State, Position> {
    state: State,
    before: Position,
    after: Position,
}

impl<State, Position: PartialEq + Clone> SnapshotHistory<State, Position> {
    /// Creates an empty history with the maximum interval between grouped edits.
    ///
    /// ```
    /// use std::time::Duration;
    /// use stratalith_history::SnapshotHistory;
    /// let _history = SnapshotHistory::<String, usize>::new(Duration::from_millis(500));
    /// ```
    pub fn new(group_delay: Duration) -> Self {
        Self {
            entries: History::default(),
            group_delay,
            last_grouped_at: None,
        }
    }

    /// Forces the next recorded edit to begin a new group.
    ///
    /// ```
    /// use std::time::Duration;
    /// use stratalith_history::SnapshotHistory;
    /// let mut history = SnapshotHistory::<String, usize>::new(Duration::from_millis(500));
    ///
    /// history.break_group();
    /// ```
    pub fn break_group(&mut self) {
        self.last_grouped_at = None;
    }

    /// Stores the state before an edit. Timestamped edits with contiguous
    /// selections within the configured interval share their first snapshot.
    ///
    /// ```
    /// use std::time::Duration;
    /// use stratalith_history::SnapshotHistory;
    /// let mut history = SnapshotHistory::new(Duration::from_millis(500));
    ///
    /// history.record(String::from("a"), 1, 2, None);
    /// ```
    pub fn record(
        &mut self,
        before_state: State,
        before: Position,
        after: Position,
        grouped_at: Option<Duration>,
    ) {
        let within_delay = grouped_at
            .zip(self.last_grouped_at)
            .and_then(|(now, last)| now.checked_sub(last))
            .is_some_and(|gap| gap <= self.group_delay);
        let entry = HistoryEntry {
            state: before_state,
            before,
            after,
        };
        self.entries.record(entry, |previous, next| {
            if within_delay && previous.after == next.before {
                previous.after = next.after.clone();
                true
            } else {
                false
            }
        });
        self.last_grouped_at = grouped_at;
    }

    /// Exchanges the stored snapshot with the live state using `restore` and
    /// restores the selection for the requested direction.
    ///
    /// ```
    /// use std::time::Duration;
    /// use stratalith_history::{SnapshotHistory, HistoryCommand};
    /// let mut history = SnapshotHistory::new(Duration::ZERO);
    /// history.record(String::from("a"), 1, 2, None);
    /// let mut live = String::from("ab");
    /// let mut caret = 2;
    ///
    /// let changed = history.execute(HistoryCommand::Undo, |saved| {
    ///     std::mem::swap(saved, &mut live);
    /// }, &mut caret);
    ///
    /// assert!(changed);
    /// assert_eq!((live.as_str(), caret), ("a", 1));
    /// ```
    pub fn execute(
        &mut self,
        command: HistoryCommand,
        restore: impl FnOnce(&mut State),
        selection: &mut Position,
    ) -> bool {
        let changed = self
            .entries
            .try_apply(command, |entry| {
                restore(&mut entry.state);
                *selection = match command {
                    HistoryCommand::Undo => entry.before.clone(),
                    HistoryCommand::Redo => entry.after.clone(),
                };
                Ok::<_, Infallible>(())
            })
            .unwrap_or_else(|never| match never {});
        if changed {
            self.break_group();
        }
        changed
    }
}
