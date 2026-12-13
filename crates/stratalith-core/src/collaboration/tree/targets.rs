use super::{ApplyError, DocumentEdit, DocumentOperation, NodeEdit, OperationId, OperationLog};
use std::collections::BTreeSet;
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, std_specs::btree::*};

#[cfg(verus_keep_ghost)]
verus! {
type Log = OperationLog<OperationId, DocumentOperation>;

pub(crate) open spec fn patch(log: &Log, id: OperationId, target: OperationId) -> bool {
    &&& target.sequence < id.sequence
    &&& log.index().contains_key(target)
    &&& log.entries()[log.index()[target] as int].edit is Patch
}

pub(crate) open spec fn valid(log: &Log, id: OperationId, targets: Seq<OperationId>) -> bool {
    forall|i: int| 0 <= i < targets.len() ==> patch(log, id, #[trigger] targets[i])
}

// Reject the first invalid target. A timestamp conflict is definitive even
// when the referenced operation has not arrived.
pub(crate) open spec fn rejected(
    log: &Log, id: OperationId, targets: Seq<OperationId>, error: ApplyError,
) -> bool {
    exists|i: int| 0 <= i < targets.len() && {
        let target = #[trigger] targets[i];
        &&& forall|j: int| 0 <= j < i ==> patch(log, id, #[trigger] targets[j])
        &&& !patch(log, id, target)
        &&& error == if target.sequence < id.sequence && !log.index().contains_key(target) {
            ApplyError::MissingDependency(target)
        } else {
            ApplyError::ConflictingOperation(id)
        }
    }
}

pub(crate) open spec fn seen<T>(xs: Seq<T>, n: int, test: spec_fn(T) -> bool) -> bool {
    exists|j: int| 0 <= j < n && test(#[trigger] xs[j])
}

proof fn step<T>(xs: Seq<T>, n: int, test: spec_fn(T) -> bool)
    requires 0 <= n < xs.len(),
    ensures seen(xs, n+1, test) == (seen(xs, n, test) || test(xs[n])),
{
    if seen(xs, n+1, test) {
        let j = choose|j: int| 0 <= j < n+1 && test(#[trigger] xs[j]);
        if j < n { assert(seen(xs, n, test)); }
    }
    if seen(xs, n, test) {
        let j = choose|j: int| 0 <= j < n && test(#[trigger] xs[j]);
        assert(seen(xs, n+1, test));
    }
}

pub(crate) open spec fn touches(edit: NodeEdit, node: OperationId) -> bool {
    edit matches NodeEdit::Text { node: x, .. } && x == node
}

pub(crate) open spec fn changes(log: &Log, target: OperationId, node: OperationId) -> bool {
    log.index().contains_key(target) && match log.entries()[log.index()[target] as int].edit {
        DocumentEdit::Patch(edits) => seen(edits@, edits@.len() as int, |e: NodeEdit| touches(e, node)),
        _ => false,
    }
}

pub(crate) open spec fn affected(log: &Log, targets: Seq<OperationId>, node: OperationId) -> bool {
    seen(targets, targets.len() as int, |t: OperationId| changes(log, t, node))
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(
    requires btree_set_wf(old(nodes)),
    ensures btree_set_wf(final(nodes)),
        forall|x: OperationId| #[trigger] final(nodes)@.contains(x) ==
            (old(nodes)@.contains(x) || seen(edits@, edits.len() as int, |e: NodeEdit| touches(e, x))),
))]
fn add(nodes: &mut BTreeSet<OperationId>, edits: &[NodeEdit]) {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= edits.len(), btree_set_wf(nodes),
            forall|x: OperationId| #[trigger] nodes@.contains(x) ==
                (old(nodes)@.contains(x) || seen(edits@, i as int, |e: NodeEdit| touches(e, x))),
        decreases edits.len() - i,
    ))]
    while i < edits.len() {
        if let NodeEdit::Text { node, .. } = &edits[i] {
            #[cfg(verus_keep_ghost)]
            proof_decl! { let ghost prior = *nodes; }
            let _fresh = nodes.insert(*node);
            #[cfg(verus_keep_ghost)]
            proof! {
                crate::operation_order::order_laws();
                lemma_btree_set_insert_ensures_if_obeys_cmp_concrete_eq(&prior, nodes, *node, _fresh);
            }
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|x: OperationId| #[trigger] nodes@.contains(x) ==
                (old(nodes)@.contains(x) || seen(edits@, i+1, |e: NodeEdit| touches(e, x))) by {
                step(edits@, i as int, |e: NodeEdit| touches(e, x));
            }
        }
        i += 1;
    }
}

// A text replica must receive the undo exactly once, even if several target
// patches edit the same node or the target list contains duplicates.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires log.valid(),
    ensures
        r.is_ok() == valid(log, id, targets@),
        r matches Err(e) ==> rejected(log, id, targets@, e),
        r matches Ok(nodes) ==> btree_set_wf(&nodes)
            && forall|x: OperationId| #[trigger] nodes@.contains(x) == affected(log, targets@, x),
))]
pub(super) fn collect(
    log: &OperationLog<OperationId, DocumentOperation>,
    id: OperationId,
    targets: &[OperationId],
) -> Result<BTreeSet<OperationId>, ApplyError> {
    let mut nodes = BTreeSet::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            log.valid(), i <= targets.len(), btree_set_wf(&nodes),
            forall|j: int| 0 <= j < i ==> patch(log, id, #[trigger] targets@[j]),
            forall|x: OperationId| #[trigger] nodes@.contains(x)
                == seen(targets@, i as int, |t: OperationId| changes(log, t, x)),
        decreases targets.len() - i,
    ))]
    while i < targets.len() {
        let target = targets[i];
        if target.sequence >= id.sequence {
            return Err(ApplyError::ConflictingOperation(id));
        }
        #[cfg(verus_keep_ghost)]
        proof! { crate::operation_order::order_laws(); }
        let Some(original) = log.get(&target) else {
            return Err(ApplyError::MissingDependency(target));
        };
        let DocumentEdit::Patch(edits) = &original.edit else {
            return Err(ApplyError::ConflictingOperation(id));
        };
        add(&mut nodes, edits.as_slice());
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|x: OperationId| #[trigger] nodes@.contains(x)
                == seen(targets@, i+1, |t: OperationId| changes(log, t, x)) by {
                step(targets@, i as int, |t: OperationId| changes(log, t, x));
            }
        }
        i += 1;
    }
    Ok(nodes)
}
