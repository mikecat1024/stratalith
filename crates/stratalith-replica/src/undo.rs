//! Stratalith selective undo. Each group has an independent last-writer-wins register.

use std::collections::{BTreeMap, btree_map::Entry};
use stratalith_crdt::{ConflictingTimestamp, LwwRegister};

/// Replicated undo-group membership. Groups start active. For each group the
/// greatest undo or redo timestamp wins, even if it arrives before the edit.
/// A redo must retain its timestamp so that an older undo cannot hide it again.
pub struct UndoneGroups<GroupId, Timestamp> {
    groups: BTreeMap<GroupId, LwwRegister<Timestamp, bool>>,
}

impl<GroupId, Timestamp> Default for UndoneGroups<GroupId, Timestamp> {
    fn default() -> Self {
        Self {
            groups: BTreeMap::new(),
        }
    }
}

impl<GroupId: Ord, Timestamp: Ord> UndoneGroups<GroupId, Timestamp> {
    /// A group without an undo or redo update is absent.
    ///
    /// ```
    /// use stratalith_replica::undo::UndoneGroups;
    /// let groups = UndoneGroups::<char, u64>::default();
    ///
    /// let undone = groups.is_undone(&'a');
    ///
    /// assert!(!undone);
    /// ```
    pub fn is_undone(&self, group: &GroupId) -> bool {
        self.groups.get(group).is_some_and(|write| *write.value())
    }

    /// Assigns membership for one group. Use a totally ordered timestamp
    /// unique to each write. Replaying the same write is idempotent.
    ///
    /// ```
    /// use stratalith_replica::undo::UndoneGroups;
    /// let mut groups = UndoneGroups::default();
    /// groups.set_undone(7, (3, "alice"), false).unwrap();
    ///
    /// groups.set_undone(7, (2, "alice"), true).unwrap();
    ///
    /// assert!(!groups.is_undone(&7));
    /// ```
    pub fn set_undone(
        &mut self,
        group: GroupId,
        timestamp: Timestamp,
        undone: bool,
    ) -> Result<(), ConflictingTimestamp> {
        let write = LwwRegister::new(timestamp, undone);
        match self.groups.entry(group) {
            Entry::Occupied(mut entry) => entry.get_mut().merge(write),
            Entry::Vacant(entry) => {
                entry.insert(write);
                Ok(())
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn replayed_and_reordered_updates_converge_independently_for_each_group() {
        let mut first = UndoneGroups::default();
        let mut second = UndoneGroups::default();
        let writes = [('a', 1, true), ('b', 2, true), ('a', 3, false)];

        for (group, stamp, undone) in writes {
            first.set_undone(group, stamp, undone).unwrap();
        }
        for (group, stamp, undone) in writes.into_iter().rev().chain(writes) {
            second.set_undone(group, stamp, undone).unwrap();
        }

        for replica in [first, second] {
            assert!(!replica.is_undone(&'a'));
            assert!(replica.is_undone(&'b'));
        }
    }
}
