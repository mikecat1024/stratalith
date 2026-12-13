use crate::{ApplyOutcome, DocumentEdit, DocumentOperation, OperationId, TextReplica};
use crate::document_effects::{ready, result};
use crate::document_log::Log;
use crate::selective::Effects;
use crate::targets::{affected, changes};
use crate::undo_update::processed;
use vstd::prelude::*;

verus! {
// A text replica only needs to agree on patches that edited that node.
// Compare the winning write as well as its value, so later deliveries
// compare against the same timestamp in both places.
pub(crate) open spec fn aligned(log: &Log, s: &Effects) -> bool {
    forall|target: OperationId, node: OperationId| #[trigger] changes(log, target, node) ==>
        s.undone.latest(target) == s.texts@[node].state.undone_groups.latest(target)
}

proof fn updated_text(
    a: &TextReplica, b: &TextReplica, id: OperationId, ids: Seq<OperationId>, flag: bool,
)
    requires !a.history.index().contains_key(id), b.ready(),
        crate::text_replica::outcome(a, b, id, id.sequence, ids, flag, Ok(ApplyOutcome::Applied)),
    ensures processed(&a.state.undone_groups, &b.state.undone_groups, ids, ((id.sequence, id), flag)),
{
    crate::text_replica::expose(a, b, id, id.sequence, ids, flag, Ok(ApplyOutcome::Applied));
}

proof fn included(log: &Log, ids: Seq<OperationId>, target: OperationId, node: OperationId)
    requires changes(log, target, node), ids.contains(target),
    ensures affected(log, ids, node),
{
    let i = ids.index_of(target);
    assert(changes(log, ids[i], node));
}

proof fn dispatch(
    log: &Log, s: &Effects, n: &Effects, nodes: Set<OperationId>,
    id: OperationId, ids: Seq<OperationId>, flag: bool,
)
    requires ready(log, s), aligned(log, s), !log.index().contains_key(id),
        forall|node: OperationId| #[trigger] nodes.contains(node) == affected(log, ids, node),
        processed(&s.undone, &n.undone, ids, ((id.sequence, id), flag)),
        crate::propagate::propagated(s.texts@, n.texts@, nodes, id, ids, flag),
    ensures aligned(log, n),
{
    assert forall|t: OperationId, node: OperationId| #[trigger] changes(log, t, node) implies
        n.undone.latest(t) == n.texts@[node].state.undone_groups.latest(t) by {
        let a = &s.texts@[node];
        let b = &n.texts@[node];
        assert(s.texts@.contains_key(node));
        assert(s.undone.latest(t) == a.state.undone_groups.latest(t));
        if nodes.contains(node) {
            assert(!a.history.index().contains_key(id));
            updated_text(a, b, id, ids, flag);
        } else {
            if ids.contains(t) { included(log, ids, t, node); }
            assert(*b == *a);
        }
    }
}

pub(crate) proof fn committed(
    log: &Log, s: &Effects, next: &Log, n: &Effects, op: DocumentOperation,
)
    requires ready(log, s), aligned(log, s), op.edit is SetUndone,
        result(log, s, next, n, op, Ok(ApplyOutcome::Applied)),
        forall|t: OperationId, node: OperationId| #[trigger] changes(next, t, node)
            == changes(log, t, node),
    ensures aligned(next, n),
{
    if let DocumentEdit::SetUndone { targets, undone } = op.edit {
        let nodes = choose|nodes: Set<OperationId>|
            (forall|node: OperationId| #[trigger] nodes.contains(node) == affected(log, targets@, node))
            && #[trigger] crate::propagate::propagated(s.texts@, n.texts@, nodes, op.id, targets@, undone);
        dispatch(log, s, n, nodes, op.id, targets@, undone);
    }
}
}
