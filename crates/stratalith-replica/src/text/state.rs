use super::admission::ApplyError;
use super::element::{ElementId, OperationId, TextOperation};
use super::reindex;
use super::run::Run;
use crate::undo::UndoneGroups;
use std::collections::BTreeMap;
#[cfg(not(verus_keep_ghost))]
use stratalith_history::{ApplyOutcome, OperationLog, RecordError};
#[cfg(verus_keep_ghost)]
use crate::{
    operation_log::{ApplyOutcome, OperationLog, RecordError},
    undo_live::{self, ready, refreshed, result},
    undo_log,
};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

type Log = OperationLog<OperationId, TextOperation>;

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
pub(super) struct UnionString {
    pub(super) runs: BTreeMap<ElementId, Run>,
    pub(super) roots: Vec<ElementId>,
    // Document order and cumulative visible scalar offsets, including tombstones.
    pub(super) order: Vec<(ElementId, usize)>,
}

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
pub(super) struct TextState {
    pub(super) union: UnionString,
    // Both sides of a selection replacement share one undo group.
    pub(super) undone_groups: UndoneGroups<OperationId, (u64, OperationId)>,
}

#[cfg(verus_keep_ghost)]
verus! {
impl UnionString {
    pub closed spec fn pristine(&self) -> bool {
        &&& vstd::std_specs::btree::btree_map_wf(&self.runs)
        &&& self.runs@ == Map::empty() && self.roots@ == seq![] && self.order@ == seq![]
    }
}

impl TextState {
    pub closed spec fn pristine(&self) -> bool {
        &&& self.union.pristine()
        &&& self.undone_groups.well_formed()
        &&& forall|id: OperationId| #[trigger] self.undone_groups.latest(id) == None
    }
}

pub(super) proof fn initial(s: &TextState)
    requires s.pristine(),
    ensures vstd::std_specs::btree::btree_map_wf(&s.union.runs),
        s.union.runs@ == Map::empty(), s.union.roots@ == seq![], s.union.order@ == seq![],
        s.undone_groups.well_formed(),
        forall|id: OperationId| #[trigger] s.undone_groups.latest(id) == None,
{}
}

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
impl Default for UnionString {
    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r.pristine()))]
    fn default() -> Self {
        Self {
            runs: BTreeMap::new(),
            roots: Vec::new(),
            order: Vec::new(),
        }
    }
}

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
impl Default for TextState {
    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r.pristine()))]
    fn default() -> Self {
        Self {
            union: UnionString::default(),
            undone_groups: UndoneGroups::default(),
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires ready(_prior, old(state)), !_prior.index().contains_key(op.id), op.edit is SetUndone,
    ensures r == Ok(()), refreshed(old(state), final(state), *op),
))]
fn refresh(_prior: &Log, state: &mut TextState, op: &TextOperation) -> Result<(), ApplyError> {
    #[cfg(verus_keep_ghost)]
    proof! { undo_log::fresh(_prior, &state.undone_groups, *op); }
    op.update_undo_groups(&mut state.undone_groups)?;
    let union = &mut state.union;
    #[cfg(verus_keep_ghost)]
    proof! {
        crate::replica_capacity::representable(union.runs@, union.roots@, &state.undone_groups);
    }
    reindex::head(&union.runs, &union.roots, &mut union.order, &state.undone_groups);
    Ok(())
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires ready(old(log), old(state)), op.edit is SetUndone,
    ensures ready(final(log), final(state)),
        result(old(log), final(log), old(state), final(state), *op, r),
))]
pub(super) fn apply_undo(
    log: &mut Log, state: &mut TextState, op: &TextOperation,
) -> Result<ApplyOutcome, ApplyError> {
    let update = {
        #[cfg_attr(verus_keep_ghost, verus_spec(r =>
            requires ready(prior, old(s)), !prior.index().contains_key(op.id), op.edit is SetUndone,
            ensures r == Ok(()), refreshed(old(s), final(s), *op),
        ))]
        |prior: &Log, s: &mut TextState| -> Result<(), ApplyError> { refresh(prior, s, op) }
    };
    #[cfg(verus_keep_ghost)]
    proof! {
        crate::operation_order::order_laws();
        assert forall|s: &mut TextState| !log.index().contains_key(op.id) && *s == *state implies
            #[trigger] update.requires((&*log, s)) by {}
    }
    #[cfg(verus_keep_ghost)]
    let _len = log.records().len();
    let outcome = log.try_record_with(op.id, op, state, update);
    #[cfg(verus_keep_ghost)]
    proof! {
        if outcome == Ok(ApplyOutcome::Applied) {
            assert(refreshed(old(state), state, *op));
            undo_live::committed(old(log), log, old(state), state, *op);
        }
    }
    match outcome {
        Ok(value) => Ok(value),
        Err(RecordError::ConflictingId) => Err(ApplyError::ConflictingOperation(op.id)),
        Err(RecordError::Apply(error)) => Err(error),
    }
}
