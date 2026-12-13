use super::{ApplyError, ApplyOutcome, RecordError, TextEdit, TextOperation, TextReplica, admission, state, tail};
#[cfg(verus_keep_ghost)]
use crate::{
    attachment::forest, first_history, first_run, replica_capacity::within_limit,
    tail_index::cached, text_replica, undo_live::ready, undo_log::Log,
};
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, std_specs::{btree::btree_map_wf, cmp::PartialEqSpec}};
#[cfg(not(verus_keep_ghost))]
type Log = super::OperationLog<super::OperationId, TextOperation>;

#[cfg(verus_keep_ghost)]
verus! {
pub(crate) open spec fn check(op: TextOperation) -> Result<(), ApplyError> {
    match op.edit {
        TextEdit::Replace { insert_after, deletes, text } =>
            match admission::decision(op.id, insert_after, deletes@, text@.len(), |_| false, |_| false) {
                Ok(_) => Ok(()),
                Err(e) => Err(e),
            },
        TextEdit::SetUndone { .. } => Ok(()),
    }
}

spec fn empty(log: &Log, s: &state::TextState) -> bool {
    &&& ready(log, s)
    &&& log.entries().len() == 0 && log.index() == Map::empty()
    &&& s.union.runs@ == Map::empty()
    &&& s.union.roots@ == seq![] && s.union.order@ == seq![]
    &&& forall|k: crate::OperationId| #[trigger] s.undone_groups.latest(k) == None
}

pub(crate) open spec fn installed(s: &state::TextState, op: TextOperation, body: Seq<char>) -> bool {
    let u = &s.union;
    &&& btree_map_wf(&u.runs)
    &&& forest(u.runs@, u.roots@) && within_limit(u.runs@)
    &&& s.undone_groups.well_formed()
    &&& forall|k: crate::OperationId| #[trigger] s.undone_groups.latest(k) == None
    &&& cached(u.runs@, u.roots@, &s.undone_groups, u.order@)
    &&& if body.len() > 0 {
        first_run::seeded(u.runs@, u.roots@, op.id, op.timestamp, body)
    } else {
        u.runs@ == Map::empty() && u.roots@ == seq![] && u.order@ == seq![]
    }
}

pub(crate) open spec fn started(replica: &TextReplica, op: TextOperation) -> bool {
    let log = &replica.history;
    &&& ready(log, &replica.state)
    &&& log.entries().len() == 1
    &&& log.index() == Map::empty().insert(op.id, 0)
    &&& log.entries()[0].eq_spec(&op)
    &&& match op.edit {
        TextEdit::Replace { text, .. } => installed(&replica.state, op, text@),
        TextEdit::SetUndone { .. } => crate::undo_update::targets(log.entries()[0])
            == crate::undo_update::targets(op) && crate::undo_update::write(log.entries()[0])
            == crate::undo_update::write(op),
    }
}

pub closed spec fn created(op: TextOperation, r: Result<TextReplica, ApplyError>) -> bool {
    match check(op) {
        Err(e) => r == Err(e),
        Ok(_) => r matches Ok(replica) && started(&replica, op),
    }
}

pub(crate) proof fn expose(
    op: TextOperation, r: Result<TextReplica, ApplyError>, body: Seq<char>,
)
    requires created(op, r), first_history::insert(op, body), 0 < body.len() <= u32::MAX as int + 1,
    ensures r.is_ok(), ready(&r.unwrap().history, &r.unwrap().state),
        r.unwrap().history.index() == Map::empty().insert(op.id, 0),
        r.unwrap().history.entries().len() == 1,
        r.unwrap().history.entries()[0].eq_spec(&op),
        forall|k: crate::OperationId| #[trigger] r.unwrap().state.undone_groups.latest(k) == None,
        first_run::seeded(r.unwrap().state.union.runs@, r.unwrap().state.union.roots@,
            op.id, op.timestamp, body),
{
    assert(check(op) == Ok(()));
}
}

// No previously inserted element or deletion mark exists here. A successful
// first replacement always appends to an empty traversal.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires empty(_log, old(s)), first_history::replacement(*op, body@),
        body@.len() <= u32::MAX as int + 1, body@.len() <= usize::MAX,
    ensures r == Ok(()), installed(final(s), *op, body@),
))]
fn install(
    _log: &Log,
    s: &mut state::TextState,
    op: &TextOperation,
    body: &str,
) -> Result<(), ApplyError> {
    let u = &mut s.union;
    let appended = tail::try_append(
        &mut u.runs, &mut u.roots, &mut u.order, &s.undone_groups, op, None, &[], body,
    );
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(appended);
        if body@.len() > 0 {
            first_run::inserted(u.runs@, u.roots@, op.id, op.timestamp, body@);
        }
    }
    if !appended {
        return Err(ApplyError::ConflictingOperation(op.id));
    }
    Ok(())
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires old(replica).pristine(),
    ensures match check(*op) {
        Err(e) => r == Err(e) && *final(replica) == *old(replica),
        Ok(_) => r == Ok(ApplyOutcome::Applied) && started(final(replica), *op),
    },
))]
pub(super) fn record(
    replica: &mut TextReplica,
    op: &TextOperation,
) -> Result<ApplyOutcome, ApplyError> {
    #[cfg(verus_keep_ghost)]
    proof! { text_replica::initial(replica); }
    let TextEdit::Replace { insert_after, deletes, text } = &op.edit else {
        let result = state::apply_undo(&mut replica.history, &mut replica.state, op);
        #[cfg(verus_keep_ghost)]
        proof! { assert(replica.history.entries().last() == replica.history.entries()[0]); }
        return result;
    };
    admission::initial(op.id, *insert_after, deletes, text)?;
    let publish = {
        #[cfg_attr(verus_keep_ghost, verus_spec(r =>
            requires empty(log, old(s)), first_history::replacement(*op, text@),
                text@.len() <= u32::MAX as int + 1, text@.len() <= usize::MAX,
            ensures r == Ok(()), installed(final(s), *op, text@),
        ))]
        |log: &Log, s: &mut state::TextState| -> Result<(), ApplyError> { install(log, s, op, text) }
    };
    #[cfg(verus_keep_ghost)]
    proof! {
        crate::operation_order::order_laws();
        assert forall|s: &mut state::TextState| *s == replica.state implies
            #[trigger] publish.requires((&replica.history, s)) by {}
    }
    let result = replica.history.try_record_with(op.id, op, &mut replica.state, publish);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(result == Ok(ApplyOutcome::Applied));
        assert(installed(&replica.state, *op, text@));
        first_history::committed(&old(replica).history, &replica.history,
            &replica.state.undone_groups, *op, text@);
        assert(replica.history.entries().last() == replica.history.entries()[0]);
    }
    match result {
        Ok(outcome) => Ok(outcome),
        Err(RecordError::ConflictingId) => Err(ApplyError::ConflictingOperation(op.id)),
        Err(RecordError::Apply(error)) => Err(error),
    }
}

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
impl TextReplica {
    /// Creates a replica containing its first operation.
    ///
    /// # Errors
    ///
    /// Returns the same validation error as applying the operation to an
    /// empty replica, including a reference to a missing insertion.
    ///
    /// # Examples
    ///
    /// ```
    /// use stratalith_replica::text::{OperationId, TextOperation, TextReplica};
    /// let id = OperationId { writer: [1; 16], sequence: 1, operation: 0 };
    /// let edit = TextReplica::default().prepare_replace(0..0, "猫🌱".into()).unwrap();
    /// let op = TextOperation { id, timestamp: 1, edit };
    ///
    /// let replica = TextReplica::from_first(&op)?;
    ///
    /// assert_eq!(replica.text(), "猫🌱");
    /// assert_eq!(replica.operations(), &[op]);
    /// # Ok::<(), stratalith_replica::text::ApplyError>(())
    /// ```
    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures created(*op, r)))]
    pub fn from_first(op: &TextOperation) -> Result<Self, ApplyError> {
        let mut replica = Self::default();
        record(&mut replica, op)?;
        Ok(replica)
    }
}
