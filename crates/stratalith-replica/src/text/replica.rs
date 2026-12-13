use super::{ApplyError, ApplyOutcome, OperationId, OperationLog, TextEdit, TextOperation, state};
#[cfg(verus_keep_ghost)]
use crate::undo_live::{ready, refreshed, result};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// Retains the original insertions and individual deletion marks for selective
/// undo. A hidden element continues to anchor other writers' insertions.
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
#[derive(Default)]
pub struct TextReplica {
    pub(super) state: state::TextState,
    pub(super) history: OperationLog<OperationId, TextOperation>,
}

#[cfg(verus_keep_ghost)]
verus! {
impl TextReplica {
    pub closed spec fn ready(&self) -> bool {
        ready(&self.history, &self.state)
    }
}

pub(crate) proof fn validity(replica: &TextReplica)
    ensures replica.ready() == ready(&replica.history, &replica.state),
{}

pub closed spec fn outcome(
    before: &TextReplica, after: &TextReplica, id: OperationId, timestamp: u64,
    targets: Seq<OperationId>, undone: bool, r: Result<ApplyOutcome, ApplyError>,
) -> bool {
    exists|ids: Vec<OperationId>| #[trigger] ids@ == targets && result(
        &before.history, &after.history, &before.state, &after.state,
        TextOperation { id, timestamp, edit: TextEdit::SetUndone { targets: ids, undone } }, r)
}

// The public method keeps its representation private. A document replica
// can use this lemma to reason about its per-node log and visible index.
pub(crate) proof fn expose(
    before: &TextReplica, after: &TextReplica, id: OperationId, timestamp: u64,
    targets: Seq<OperationId>, undone: bool, r: Result<ApplyOutcome, ApplyError>,
)
    requires after.ready(), outcome(before, after, id, timestamp, targets, undone, r),
    ensures ready(&after.history, &after.state),
        before.history.index().contains_key(id) ==> *after == *before,
        !before.history.index().contains_key(id) ==> {
            let last = after.history.entries().last();
            &&& r == Ok(ApplyOutcome::Applied)
            &&& after.history.index() == before.history.index().insert(id, before.history.entries().len() as usize)
            &&& after.history.entries() == before.history.entries().push(last)
            &&& last.id == id && last.timestamp == timestamp
            &&& match last.edit {
                TextEdit::SetUndone { targets: ids, undone: flag } => ids@ == targets && flag == undone,
                _ => false,
            }
            &&& refreshed(&before.state, &after.state, last)
        },
{
    let ids = choose|ids: Vec<OperationId>| #[trigger] ids@ == targets && result(
        &before.history, &after.history, &before.state, &after.state,
        TextOperation { id, timestamp, edit: TextEdit::SetUndone { targets: ids, undone } }, r);
    let op = TextOperation { id, timestamp, edit: TextEdit::SetUndone { targets: ids, undone } };
    assert(result(&before.history, &after.history, &before.state, &after.state, op, r));
}
}

impl TextReplica {
    /// Applies a selective undo or redo to the specified operations.
    /// Delivering the same update again leaves the replica unchanged.
    ///
    /// ```
    /// use stratalith_history::ApplyOutcome;
    /// use stratalith_replica::text::{OperationId, TextOperation, TextReplica};
    /// let mut replica = TextReplica::default();
    /// let target = OperationId { writer: [1; 16], sequence: 1, operation: 0 };
    /// let edit = replica.prepare_replace(0..0, "猫".into()).unwrap();
    /// replica.apply(&TextOperation { id: target, timestamp: 1, edit })?;
    /// let undo = OperationId { sequence: 2, ..target };
    /// assert_eq!(replica.set_undone(undo, 2, &[target], true)?, ApplyOutcome::Applied);
    /// assert_eq!(replica.text(), "");
    /// assert_eq!(replica.set_undone(undo, 2, &[target], true)?, ApplyOutcome::Duplicate);
    /// let redo = OperationId { sequence: 3, ..target };
    /// replica.set_undone(redo, 3, &[target], false)?;
    /// assert_eq!(replica.text(), "猫");
    /// # Ok::<(), stratalith_replica::text::ApplyError>(())
    /// ```
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).ready(),
        ensures final(self).ready(), outcome(old(self), final(self), id, timestamp, targets@, undone, r),
    ))]
    pub fn set_undone(
        &mut self,
        id: OperationId,
        timestamp: u64,
        targets: &[OperationId],
        undone: bool,
    ) -> Result<ApplyOutcome, ApplyError> {
        let mut ids = Vec::with_capacity(targets.len());
        ids.extend_from_slice(targets);
        #[cfg(verus_keep_ghost)]
        proof! { assert(ids@ =~= targets@); }
        let op = TextOperation {
            id,
            timestamp,
            edit: TextEdit::SetUndone { targets: ids, undone },
        };
        state::apply_undo(&mut self.history, &mut self.state, &op)
    }
}
