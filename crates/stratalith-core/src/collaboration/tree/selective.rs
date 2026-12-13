use super::{
    ApplyError, ApplyOutcome, DocumentEdit, DocumentOperation, OperationId, OperationLog, RecordError,
    TextReplica, UndoState, dependencies, document_membership, propagate, targets,
};
use std::collections::BTreeMap;
#[cfg(verus_keep_ghost)]
use crate::{document_effects::{accepted, committed, fresh, ready, result, updated}, document_flags::aligned};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

type Log = OperationLog<OperationId, DocumentOperation>;

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
impl DocumentOperation {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r.id == id, r.dependencies@ == dependencies@,
            r.edit matches DocumentEdit::SetUndone { targets: ids, undone: flag }
                && ids@ == targets@ && flag == undone,
    ))]
    pub(crate) fn reversal(
        id: OperationId,
        dependencies: Vec<OperationId>,
        targets: &Vec<OperationId>,
        undone: bool,
    ) -> Self {
        Self {
            id,
            dependencies,
            edit: DocumentEdit::SetUndone { targets: targets.clone(), undone },
        }
    }
}

// Selective undo affects both the structural replay and the text of each
// edited node. The log commits only after both parts have been updated.
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
pub(super) struct Effects {
    pub(super) undone: UndoState,
    pub(super) texts: BTreeMap<OperationId, TextReplica>,
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures ready(&r.0, &r.1), aligned(&r.0, &r.1),
        r.0.entries().len() == 0, r.0.index() == Map::empty(), r.1.texts@ == Map::empty(),
        forall|t: OperationId| #[trigger] r.1.undone.latest(t) == None,
))]
pub(super) fn empty() -> (Log, Effects) {
    let log = Log::default();
    let state = Effects { undone: UndoState::default(), texts: BTreeMap::new() };
    #[cfg(verus_keep_ghost)]
    proof! { crate::document_winners::empty(&log, &state.undone); }
    (log, state)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires ready(log, old(state)), !log.index().contains_key(op.id), op.edit is SetUndone,
    ensures updated(log, old(state), final(state), *op, r),
))]
fn apply_new(log: &Log, state: &mut Effects, op: &DocumentOperation) -> Result<(), ApplyError> {
    dependencies::validate(log, op)?;
    let DocumentEdit::SetUndone { targets, undone } = &op.edit else {
        return Err(ApplyError::ConflictingOperation(op.id));
    };
    let affected = targets::collect(log, op.id, targets)?;
    #[cfg(verus_keep_ghost)]
    proof! { fresh(log, state, op.id, targets@, *undone, affected@); }
    document_membership::update(&mut state.undone, op.id, targets, *undone);
    let outcome = propagate::send(&mut state.texts, &affected, op.id, targets, *undone);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(accepted(log, *op));
        assert(propagate::propagated(old(state).texts@, state.texts@, affected@, op.id, targets@, *undone));
        assert(forall|node: OperationId| #[trigger] affected@.contains(node) == targets::affected(log, targets@, node));
        assert(updated(log, old(state), state, *op, outcome));
    }
    outcome
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires ready(old(log), old(state)), op.edit is SetUndone,
    ensures ready(final(log), final(state)),
        aligned(old(log), old(state)) ==> aligned(final(log), final(state)),
        result(old(log), old(state), final(log), final(state), *op, r),
))]
pub(super) fn apply(
    log: &mut Log,
    state: &mut Effects,
    op: &DocumentOperation,
) -> Result<ApplyOutcome, ApplyError> {
    let publish = {
        #[cfg_attr(verus_keep_ghost, verus_spec(r =>
            requires ready(prior, old(s)), !prior.index().contains_key(op.id), op.edit is SetUndone,
            ensures updated(prior, old(s), final(s), *op, r),
        ))]
        |prior: &Log, s: &mut Effects| -> Result<(), ApplyError> { apply_new(prior, s, op) }
    };
    #[cfg(verus_keep_ghost)]
    proof! {
        crate::operation_order::order_laws();
        assert forall|s: &mut Effects| !log.index().contains_key(op.id) && *s == *state implies
            #[trigger] publish.requires((&*log, s)) by {}
        if log.index().contains_key(op.id) {
            crate::document_log::equality(log.entries()[log.index()[op.id] as int], *op);
        }
    }
    #[cfg(verus_keep_ghost)]
    let _len = log.records().len();
    let outcome = log.try_record_with(op.id, op, state, publish);
    #[cfg(verus_keep_ghost)]
    proof! {
        if outcome == Ok(ApplyOutcome::Applied) {
            assert(updated(old(log), old(state), state, *op, Ok(())));
            assert(accepted(old(log), *op));
            committed(old(log), old(state), log, state, *op);
            if aligned(old(log), old(state)) {
                crate::document_flags::committed(old(log), old(state), log, state, *op);
            }
        }
    }
    match outcome {
        Ok(value) => Ok(value),
        Err(RecordError::ConflictingId) => Err(ApplyError::ConflictingOperation(op.id)),
        Err(RecordError::Apply(error)) => Err(error),
    }
}
