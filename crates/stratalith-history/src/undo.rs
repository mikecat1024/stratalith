//! Local history ordered by [undo group](https://xi-editor.io/docs/crdt-details.html).
//! One group is applied per undo or redo. Callers choose its representation:
//! for example a group of operation IDs, or the state needed to reverse a batch.

use super::boundary::HistoryCommand;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
pub struct UndoHistory<Group> {
    groups: Vec<Group>,
    // Groups before this boundary are applied; groups after it can be redone.
    applied: usize,
    group_open: bool,
}

#[cfg(verus_keep_ghost)]
verus! {
impl<Group> UndoHistory<Group> {
    pub closed spec fn entries(&self) -> Seq<Group> { self.groups@ }

    pub closed spec fn boundary(&self) -> usize { self.applied }

    pub closed spec fn is_open(&self) -> bool { self.group_open }

    pub open spec fn valid(&self) -> bool {
        &&& self.boundary() <= self.entries().len()
        &&& self.is_open() ==> 0 < self.boundary() == self.entries().len()
    }

    pub open spec fn target(&self, command: HistoryCommand) -> Option<(usize, usize)> {
        let n = self.boundary();
        match command {
            HistoryCommand::Undo if n > 0 => Some(((n - 1) as usize, (n - 1) as usize)),
            HistoryCommand::Redo if n < self.entries().len() => Some((n, (n + 1) as usize)),
            _ => None,
        }
    }
}

pub closed spec fn closed<Group>(before: UndoHistory<Group>, after: UndoHistory<Group>) -> bool {
    after == UndoHistory { group_open: false, ..before }
}

pub closed spec fn moved<Group>(before: UndoHistory<Group>, after: UndoHistory<Group>, next: usize) -> bool {
    after == UndoHistory { applied: next, group_open: false, ..before }
}

pub proof fn returned<Group>(a: UndoHistory<Group>, b: UndoHistory<Group>, c: UndoHistory<Group>)
    requires moved(a, b, b.boundary()), moved(b, c, a.boundary()),
    ensures closed(a, c),
{}

pub proof fn closed_properties<Group>(before: UndoHistory<Group>, after: UndoHistory<Group>)
    requires closed(before, after),
    ensures
        after.entries() == before.entries(), after.boundary() == before.boundary(), !after.is_open(),
        before.valid() ==> after.valid(),
        !before.is_open() ==> after == before,
        after.target(HistoryCommand::Undo) == before.target(HistoryCommand::Undo),
        after.target(HistoryCommand::Redo) == before.target(HistoryCommand::Redo),
{}
}

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
impl<Group> Default for UndoHistory<Group> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r.valid(), r.entries() == seq![], r.boundary() == 0, !r.is_open(),
    ))]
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
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires old(self).valid(), old(self).boundary() < usize::MAX,
        ensures final(self).valid(), final(self).is_open(),
            final(self).boundary() == old(self).boundary() + 1,
            final(self).entries() == old(self).entries().take(old(self).boundary() as int).push(group),
    ))]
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
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).valid(),
        ensures final(self).valid(), final(self).boundary() == old(self).boundary(),
            final(self).is_open() == old(self).is_open(),
            r.is_some() == old(self).is_open(),
            match r {
                None => *final(self) == *old(self),
                Some(g) => *g == old(self).entries().last()
                    && final(self).entries() == old(self).entries().drop_last().push(*final(g)),
            },
    ))]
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
    #[cfg_attr(verus_keep_ghost, verus_spec(
        ensures closed(*old(self), *final(self)),
    ))]
    pub fn close_group(&mut self) {
        self.group_open = false;
    }

    /// Returns the group that the next undo or redo would apply.
    /// Looking up a group leaves the current group open for further edits.
    ///
    /// ```
    /// use stratalith_history::{HistoryCommand, UndoHistory};
    /// let mut history = UndoHistory::default();
    /// history.record(42);
    ///
    /// assert_eq!(history.target_group(HistoryCommand::Undo), Some(&42));
    /// assert_eq!(history.target_group(HistoryCommand::Redo), None);
    /// ```
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.valid(),
        ensures r == match self.target(command) {
            Some((i, _)) => Some(&self.entries()[i as int]),
            None => None,
        },
    ))]
    pub fn target_group(&self, command: HistoryCommand) -> Option<&Group> {
        let (index, _) = command.target(self.applied, self.groups.len())?;
        Some(&self.groups[index])
    }

    /// Gives the callback a shared reference to the target group. Only success
    /// moves the boundary and closes the group. A missing target returns false
    /// without invoking the callback. Callers own any callback side effects.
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
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).valid(),
            match old(self).target(command) {
                Some((i, _)) => apply.requires((&old(self).entries()[i as int],)),
                None => true,
            },
        ensures final(self).valid(),
            final(self).entries() == old(self).entries(),
            r != Ok(true) ==> *final(self) == *old(self),
            (r == Ok(false)) == old(self).target(command).is_none(),
            match old(self).target(command) {
                None => true,
                Some((i, next)) => match r {
                    Ok(changed) => {
                        &&& changed && final(self).boundary() == next && !final(self).is_open()
                        &&& moved(*old(self), *final(self), next)
                        &&& apply.ensures((&old(self).entries()[i as int],), Ok(()))
                    },
                    Err(e) => apply.ensures((&old(self).entries()[i as int],), Err(e)),
                },
            },
    ))]
    pub fn try_apply<E>(
        &mut self,
        command: HistoryCommand,
        apply: impl FnOnce(&Group) -> Result<(), E>,
    ) -> Result<bool, E> {
        let run = {
            #[cfg_attr(verus_keep_ghost, verus_spec(r =>
                requires apply.requires((group,)),
                ensures apply.ensures((group,), r),
            ))]
            |group: &Group, _: &mut ()| -> Result<(), E> { apply(group) }
        };
        self.try_apply_with(command, &mut (), run)
    }

    /// Applies the target group to caller-owned state.
    ///
    /// On success, moves the history boundary, closes the group and returns
    /// `Ok(true)`. If no group is available, returns `Ok(false)` without
    /// calling `apply`.
    ///
    /// # Errors
    ///
    /// Propagates callback errors and leaves the history unchanged. Any
    /// changes the callback made to `state` remain visible.
    ///
    /// # Examples
    ///
    /// ```
    /// use stratalith_history::{HistoryCommand, UndoHistory};
    /// let mut history = UndoHistory::default();
    /// let mut text = String::from("draft");
    /// let old_len = text.len();
    /// text.push('!');
    /// history.record(old_len);
    ///
    /// let changed = history
    ///     .try_apply_with(HistoryCommand::Undo, &mut text, |len, text| {
    ///         text.truncate(*len);
    ///         Ok::<_, ()>(())
    ///     })
    ///     .unwrap();
    ///
    /// assert!(changed);
    /// assert_eq!(text, "draft");
    /// ```
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).valid(),
            match old(self).target(command) {
                Some((i, _)) => forall|s: &mut S| *s == *old(state)
                    ==> #[trigger] apply.requires((&old(self).entries()[i as int], s)),
                None => true,
            },
        ensures final(self).valid(),
            final(self).entries() == old(self).entries(),
            r != Ok(true) ==> *final(self) == *old(self),
            (r == Ok(false)) == old(self).target(command).is_none(),
            match old(self).target(command) {
                None => *final(state) == *old(state),
                Some((i, next)) => match r {
                    Ok(changed) => {
                        &&& changed && final(self).boundary() == next && !final(self).is_open()
                        &&& moved(*old(self), *final(self), next)
                        &&& exists|s: &mut S| *s == *old(state) && *final(s) == *final(state)
                            && #[trigger] apply.ensures((&old(self).entries()[i as int], s), Ok(()))
                    },
                    Err(e) => exists|s: &mut S| *s == *old(state) && *final(s) == *final(state)
                        && #[trigger] apply.ensures((&old(self).entries()[i as int], s), Err(e)),
                },
            },
    ))]
    pub fn try_apply_with<S, E>(
        &mut self,
        command: HistoryCommand,
        state: &mut S,
        apply: impl FnOnce(&Group, &mut S) -> Result<(), E>,
    ) -> Result<bool, E> {
        let Some((index, next)) = command.target(self.applied, self.groups.len()) else {
            return Ok(false);
        };
        apply(&self.groups[index], state)?;
        self.applied = next;
        self.close_group();
        Ok(true)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn callback_state_tracks_failed_and_retried_undo_but_skips_missing_targets() {
        let mut history = UndoHistory::default();
        history.record(42);
        let mut attempts = Vec::new();
        let mut undo = |result| {
            history.try_apply_with(HistoryCommand::Undo, &mut attempts, |group, seen| {
                seen.push(*group);
                result
            })
        };

        assert_eq!(undo(Err("retry")), Err("retry"));
        assert_eq!(undo(Ok(())), Ok(true));
        assert_eq!(undo(Ok(())), Ok(false));
        assert_eq!(attempts, [42, 42]);
        assert_eq!(history.target_group(HistoryCommand::Redo), Some(&42));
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
    fn retry_and_redo_see_the_same_group() {
        let mut history = UndoHistory::default();
        history.record(10);
        history.record(20);
        assert_eq!(history.target_group(HistoryCommand::Undo), Some(&20));
        assert_eq!(history.target_group(HistoryCommand::Redo), None);
        let failed = history.try_apply(HistoryCommand::Undo, |group: &i32| {
            assert_eq!(*group, 20);
            Err("retry")
        });
        assert_eq!(failed, Err("retry"));
        assert_eq!(history.open_group_mut().copied(), Some(20));
        assert_eq!(history.groups, [10, 20]);
        assert_eq!(history.applied, 2);

        let retry = history.try_apply(HistoryCommand::Undo, |group| {
            assert_eq!(*group, 20);
            Ok::<_, ()>(())
        });
        assert_eq!(retry, Ok(true));
        history.close_group();
        assert_eq!(history.groups, [10, 20]);
        assert_eq!(history.applied, 1);
        assert!(history.open_group_mut().is_none());
        assert_eq!(history.target_group(HistoryCommand::Undo), Some(&10));
        assert_eq!(history.target_group(HistoryCommand::Redo), Some(&20));

        let failed = history.try_apply(HistoryCommand::Redo, |_| Err("retry"));
        assert_eq!(failed, Err("retry"));
        assert_eq!(history.applied, 1);
        assert!(history.open_group_mut().is_none());
        let redo = history.try_apply(HistoryCommand::Redo, |group| {
            assert_eq!(*group, 20);
            Ok::<_, ()>(())
        });
        assert_eq!(redo, Ok(true));
        assert_eq!(history.groups, [10, 20]);
        assert_eq!(history.applied, 2);
        assert!(history.open_group_mut().is_none());
        let missing = history.try_apply::<()>(HistoryCommand::Redo, |_| unreachable!());
        assert_eq!(missing, Ok(false));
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
