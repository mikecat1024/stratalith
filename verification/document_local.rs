use crate::{ApplyOutcome, DocumentEdit, DocumentOperation, OperationId};
use crate::document_effects::{accepted, result};
use crate::document_trace::{patches, valid, Reply, State};
use crate::document_winners::{issued, records};
use crate::undo_order::later;
use crate::undo_update::processed;
use crate::{dependencies, targets};
use vstd::prelude::*;

verus! {
pub(crate) open spec fn linked(s: State, ids: Seq<OperationId>, time: u64) -> bool {
    &&& valid(s)
    &&& forall|k: OperationId| #[trigger] s.0.index().contains_key(k) ==> k.sequence <= time
    &&& forall|i: int| 0 <= i < ids.len() ==> {
        let k = #[trigger] ids[i];
        &&& s.0.index().contains_key(k)
        &&& s.0.entries()[s.0.index()[k] as int].edit is Patch
    }
}

pub(crate) open spec fn known(s: State, deps: Seq<OperationId>) -> bool {
    forall|i: int| 0 <= i < deps.len() ==> s.0.index().contains_key(#[trigger] deps[i])
}

// A local write has a larger sequence than every possible previous winner,
// independently of the writer tie-break and any repeats in the target list.
proof fn wins(a: State, b: State, time: u64, ids: Seq<OperationId>, id: OperationId, flag: bool)
    requires linked(a, ids, time), id.sequence > time,
        processed(&a.1.undone, &b.1.undone, ids, ((id.sequence, id), flag)),
    ensures forall|k: OperationId| #[trigger] b.1.undone.latest(k) ==
        if ids.contains(k) { Some(((id.sequence, id), flag)) } else { a.1.undone.latest(k) },
{
    assert forall|k: OperationId| #[trigger] b.1.undone.latest(k) ==
        (if ids.contains(k) { Some(((id.sequence, id), flag)) } else { a.1.undone.latest(k) }) by {
        if let Some(w) = a.1.undone.latest(k) {
            assert(issued(&a.0, k, w));
            let i = choose|i: int| 0 <= i < a.0.entries().len() &&
                records(#[trigger] a.0.entries()[i], k, w);
            assert(a.0.index().contains_key(a.0.entries()[i].id));
            assert(later((id.sequence, id), w.0));
        }
    }
}

pub(crate) proof fn publish(
    a: State, b: State, op: DocumentOperation, r: Reply, time: u64, ids: Seq<OperationId>, flag: bool,
)
    requires
        linked(a, ids, time), known(a, op.dependencies@), valid(b),
        op.id.operation == 0, op.id.sequence == time + 1,
        op.edit matches DocumentEdit::SetUndone { targets, undone } && targets@ == ids && undone == flag,
        result(&a.0, &a.1, &b.0, &b.1, op, r),
    ensures
        r == Ok(ApplyOutcome::Applied), linked(b, ids, op.id.sequence),
        forall|k: OperationId| #[trigger] b.1.undone.inactive(k) ==
            if ids.contains(k) { flag } else { a.1.undone.inactive(k) },
        forall|id: OperationId| #[trigger] b.0.index().contains_key(id) ==
            (a.0.index().contains_key(id) || id == op.id),
        patches(&a.0, &b.0),
{
    assert(!a.0.index().contains_key(op.id));
    assert(dependencies::admissible(&a.0, &op));
    assert(targets::valid(&a.0, op.id, ids));
    assert(accepted(&a.0, op));
    assert(r == Ok(ApplyOutcome::Applied));
    wins(a, b, time, ids, op.id, flag);

    let xs = a.0.entries();
    let ys = b.0.entries();
    assert(ys[xs.len() as int] == ys.last());
    assert(b.0.index()[op.id] == xs.len());
    assert(ys[b.0.index()[op.id] as int].edit is SetUndone);
    assert forall|k: OperationId| #[trigger] a.0.index().contains_key(k) implies {
        &&& b.0.index()[k] == a.0.index()[k]
        &&& ys[b.0.index()[k] as int] == xs[a.0.index()[k] as int]
    } by {
        assert(a.0.index()[k] < xs.len());
    }
    assert forall|t: OperationId, node: OperationId| #[trigger] targets::changes(&b.0, t, node)
        == targets::changes(&a.0, t, node) by {
        if t != op.id { assert(b.0.index().contains_key(t) == a.0.index().contains_key(t)); }
    }
}
}
