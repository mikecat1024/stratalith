use crate::{ApplyError, ApplyOutcome, DocumentEdit, DocumentOperation, OperationId};
use crate::{dependencies, document_log, document_membership, document_winners, propagate, targets};
use crate::{document_log::{indexed, Log, same}, selective::Effects, text_replica, undo_live, undo_update::processed};
use vstd::{prelude::*, std_specs::btree::btree_map_wf};

verus! {
// A node's log is sparse: a document operation can be absent from it.
// Conversely a recorded text patch must already have reached its node.
pub(crate) open spec fn ready(log: &Log, s: &Effects) -> bool {
    &&& indexed(log)
    &&& s.undone.well_formed()
    &&& document_winners::holds(log, &s.undone)
    &&& btree_map_wf(&s.texts)
    &&& forall|node: OperationId| #[trigger] s.texts@.contains_key(node) ==> {
        let t = s.texts@[node];
        &&& undo_live::ready(&t.history, &t.state)
        &&& forall|k: OperationId| #[trigger] t.history.index().contains_key(k) ==> log.index().contains_key(k)
    }
    &&& forall|k: OperationId, node: OperationId| #[trigger] targets::changes(log, k, node) ==>
        s.texts@.contains_key(node) && s.texts@[node].history.index().contains_key(k)
}

pub(crate) open spec fn accepted(log: &Log, op: DocumentOperation) -> bool {
    &&& dependencies::admissible(log, &op)
    &&& op.edit matches DocumentEdit::SetUndone { targets, .. } && targets::valid(log, op.id, targets@)
}

pub(crate) open spec fn updated(
    log: &Log, a: &Effects, b: &Effects, op: DocumentOperation, r: Result<(), ApplyError>,
) -> bool {
    &&& r.is_ok() == accepted(log, op)
    &&& match r {
        Err(e) => *a == *b && if dependencies::admissible(log, &op) {
            op.edit matches DocumentEdit::SetUndone { targets, .. }
                && targets::rejected(log, op.id, targets@, e)
        } else { dependencies::rejected(log, &op, e) },
        Ok(_) => op.edit matches DocumentEdit::SetUndone { targets, undone } && {
            &&& b.undone.well_formed()
            &&& btree_map_wf(&b.texts)
            &&& processed(&a.undone, &b.undone, targets@, ((op.id.sequence, op.id), undone))
            &&& exists|nodes: Set<OperationId>| (forall|node: OperationId|
                #[trigger] nodes.contains(node) == targets::affected(log, targets@, node))
                && #[trigger] propagate::propagated(a.texts@, b.texts@, nodes, op.id, targets@, undone)
        },
    }
}

pub(crate) open spec fn result(
    log: &Log, a: &Effects, next: &Log, b: &Effects, op: DocumentOperation, r: Result<ApplyOutcome, ApplyError>,
) -> bool {
    if log.index().contains_key(op.id) {
        &&& *log == *next && *a == *b
        &&& r == if same(log.entries()[log.index()[op.id] as int], op) {
            Ok(ApplyOutcome::Duplicate)
        } else { Err(ApplyError::ConflictingOperation(op.id)) }
    } else if accepted(log, op) {
        &&& r == Ok(ApplyOutcome::Applied)
        &&& updated(log, a, b, op, Ok(()))
        &&& next.entries() == log.entries().push(next.entries().last())
        &&& same(next.entries().last(), op)
        &&& next.index() == log.index().insert(op.id, log.entries().len() as usize)
    } else {
        &&& *log == *next && *a == *b
        &&& r matches Err(e) && updated(log, a, b, op, Err(e))
    }
}

pub(crate) proof fn fresh(
    log: &Log, s: &Effects, id: OperationId, ids: Seq<OperationId>, flag: bool, affected: Set<OperationId>,
)
    requires ready(log, s), !log.index().contains_key(id),
        forall|n: OperationId| #[trigger] affected.contains(n) == targets::affected(log, ids, n),
    ensures document_membership::safe(&s.undone, id, ids, flag),
        forall|node: OperationId| #[trigger] affected.contains(node) ==> {
            &&& s.texts@.contains_key(node)
            &&& undo_live::ready(&s.texts@[node].history, &s.texts@[node].state)
            &&& !s.texts@[node].history.index().contains_key(id)
        },
{
    document_winners::fresh(log, &s.undone, id, ids, flag);
    assert forall|node: OperationId| #[trigger] affected.contains(node) implies {
        &&& s.texts@.contains_key(node)
        &&& undo_live::ready(&s.texts@[node].history, &s.texts@[node].state)
        &&& !s.texts@[node].history.index().contains_key(id)
    } by {
        let i = choose|i: int| 0 <= i < ids.len() && targets::changes(log, #[trigger] ids[i], node);
        assert(targets::changes(log, ids[i], node));
        assert(s.texts@.contains_key(node));
    }
}

pub(crate) proof fn committed(
    log: &Log, a: &Effects, next: &Log, b: &Effects, op: DocumentOperation,
)
    requires ready(log, a), op.edit is SetUndone, updated(log, a, b, op, Ok(())),
        log.appended(next, op.id, &op), next.valid(), log.entries().len() <= usize::MAX,
    ensures ready(next, b), result(log, a, next, b, op, Ok(ApplyOutcome::Applied)),
        forall|t: OperationId, node: OperationId| #[trigger] targets::changes(next, t, node)
            == targets::changes(log, t, node),
{
    document_log::committed(log, next, op);
    if let DocumentEdit::SetUndone { targets, undone } = op.edit {
        document_winners::committed(log, next, &a.undone, &b.undone, op, targets@, undone);
        let nodes = choose|nodes: Set<OperationId>| (forall|node: OperationId|
            #[trigger] nodes.contains(node) == targets::affected(log, targets@, node))
            && #[trigger] propagate::propagated(a.texts@, b.texts@, nodes, op.id, targets@, undone);
        assert forall|node: OperationId| #[trigger] b.texts@.contains_key(node) implies {
            let t = b.texts@[node];
            &&& undo_live::ready(&t.history, &t.state)
            &&& forall|k: OperationId| #[trigger] t.history.index().contains_key(k) ==
                (a.texts@[node].history.index().contains_key(k) || (nodes.contains(node) && k == op.id))
        } by {
            assert(a.texts@.contains_key(node));
            if nodes.contains(node) {
                assert(!a.texts@[node].history.index().contains_key(op.id));
                text_replica::expose(&a.texts@[node], &b.texts@[node], op.id, op.id.sequence,
                    targets@, undone, Ok(ApplyOutcome::Applied));
            }
        }
        assert forall|node: OperationId| #[trigger] b.texts@.contains_key(node) implies {
            let t = b.texts@[node];
            &&& undo_live::ready(&t.history, &t.state)
            &&& forall|k: OperationId| #[trigger] t.history.index().contains_key(k) ==> next.index().contains_key(k)
        } by {
            assert(a.texts@.contains_key(node));
            assert forall|k: OperationId| #[trigger] b.texts@[node].history.index().contains_key(k)
                implies next.index().contains_key(k) by {
                if k != op.id { assert(a.texts@[node].history.index().contains_key(k)); }
            }
        }
        assert forall|k: OperationId, node: OperationId| #[trigger] targets::changes(next, k, node) implies
            b.texts@.contains_key(node) && b.texts@[node].history.index().contains_key(k) by {
            assert(targets::changes(log, k, node));
            assert(b.texts@.contains_key(node));
        }
    }
}
}
