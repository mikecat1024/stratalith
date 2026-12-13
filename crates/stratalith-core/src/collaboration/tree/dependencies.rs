use super::{ApplyError, DocumentOperation, OperationId, OperationLog};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {
// Duplicate detection and edit-specific checks are separate from the header.
pub(crate) open spec fn admissible(
    log: &OperationLog<OperationId, DocumentOperation>, op: &DocumentOperation,
) -> bool {
    &&& op.id.operation == 0 && op.id.sequence > 0
    &&& forall|i: int| 0 <= i < op.dependencies@.len() ==> {
        let dep = #[trigger] op.dependencies@[i];
        log.index().contains_key(dep) && dep.sequence < op.id.sequence
    }
}

// The operation ID takes priority. Within the first failing dependency,
// a missing entry takes priority over an invalid timestamp.
pub(crate) open spec fn rejected(
    log: &OperationLog<OperationId, DocumentOperation>, op: &DocumentOperation, error: ApplyError,
) -> bool {
    if op.id.operation != 0 || op.id.sequence == 0 {
        error == ApplyError::ConflictingOperation(op.id)
    } else {
        exists|i: int| 0 <= i < op.dependencies@.len() && {
            let dep = #[trigger] op.dependencies@[i];
            &&& forall|j: int| 0 <= j < i ==> {
                let prior = #[trigger] op.dependencies@[j];
                log.index().contains_key(prior) && prior.sequence < op.id.sequence
            }
            &&& if log.index().contains_key(dep) {
                dep.sequence >= op.id.sequence && error == ApplyError::ConflictingOperation(op.id)
            } else {
                error == ApplyError::MissingDependency(dep)
            }
        }
    }
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires log.valid(),
    ensures r.is_ok() == admissible(log, op),
        r matches Err(e) ==> rejected(log, op, e),
))]
pub(super) fn validate(
    log: &OperationLog<OperationId, DocumentOperation>,
    op: &DocumentOperation,
) -> Result<(), ApplyError> {
    if op.id.operation != 0 || op.id.sequence == 0 {
        return Err(ApplyError::ConflictingOperation(op.id));
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            log.valid(), op.id.operation == 0, op.id.sequence > 0, i <= op.dependencies.len(),
            forall|j: int| 0 <= j < i ==> {
                let prior = #[trigger] op.dependencies@[j];
                log.index().contains_key(prior) && prior.sequence < op.id.sequence
            },
        decreases op.dependencies.len() - i,
    ))]
    while i < op.dependencies.len() {
        let dep = &op.dependencies[i];
        #[cfg(verus_keep_ghost)]
        proof! { crate::operation_order::order_laws(); }
        if log.get(dep).is_none() {
            return Err(ApplyError::MissingDependency(*dep));
        }
        if dep.sequence >= op.id.sequence {
            return Err(ApplyError::ConflictingOperation(op.id));
        }
        i += 1;
    }
    Ok(())
}
