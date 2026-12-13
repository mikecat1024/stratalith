use crate::{
    DocumentOperation, OperationId, UndoState, catalog::Events, document_effects,
    document_log::{Log, indexed}, document_winners::{greatest, holds, issued, source},
    replay_layout::{scan::{covered, events, sorted}, structural_index::structural},
    scan_order::stamps, selective::Effects, structural_log::{complete, exact, found, stamp},
    undo_order::{later, pair}, undo_update::{Stamp, Write},
};
use vstd::prelude::*;

verus! {
// A patch starts active. Only a greatest SetUndone write targeting its
// ID can hide it. Delivery order and the cached undo register play no role.
pub(crate) open spec fn active(log: &Log, id: OperationId) -> bool {
    !(exists|w: Write| #[trigger] greatest(log, id, Some(w)) && w.1)
}

pub(crate) proof fn agrees(log: &Log, groups: &UndoState, id: OperationId)
    requires indexed(log), holds(log, groups),
    ensures active(log, id) == !groups.inactive(id),
{
    let best = groups.latest(id);
    assert(greatest(log, id, best));
    if groups.inactive(id) {
        assert(greatest(log, id, Some(best.unwrap())));
        assert(!active(log, id));
    } else if !active(log, id) {
        let w = choose|w: Write| #[trigger] greatest(log, id, Some(w)) && w.1;
        assert(issued(log, id, w));
        assert(best.is_some());
        let b = best.unwrap();
        assert(issued(log, id, b));
        pair(w.0, b.0);
        assert(w.0 == b.0);
        // Equal stamps name the same log entry, including its undo flag.
        source(log, id, w);
        source(log, id, b);
        assert(w == b);
    }
}

pub(crate) open spec fn row(log: &Log, p: Stamp, event: (DocumentOperation, bool)) -> bool {
    let op = event.0;
    &&& structural(op) && stamp(op) == p
    &&& log.index().contains_key(op.id)
    &&& op == log.entries()[log.index()[op.id] as int]
    &&& event.1 == active(log, op.id)
}

pub(crate) open spec fn canonical(log: &Log, index: Set<Stamp>, input: Events) -> bool {
    let rows = stamps(index);
    &&& sorted(index, rows) && input.len() == rows.len()
    &&& forall|i: int| 0 <= i < input.len() ==> row(log, rows[i], #[trigger] input[i])
    &&& forall|i: int, j: int| 0 <= i < j < input.len() ==>
        (#[trigger] input[i]).0.id != (#[trigger] input[j]).0.id
    &&& forall|i: int| 0 <= i < log.entries().len() && structural(#[trigger] log.entries()[i])
        ==> input.contains((log.entries()[i], active(log, log.entries()[i].id)))
}

// Every structural patch occurs exactly once, including inactive patches
// whose original placements can still anchor other nodes.
proof fn membership(log: &Log, index: Set<Stamp>, input: Events)
    requires
        indexed(log), exact(log, index), sorted(index, stamps(index)),
        input.len() == stamps(index).len(),
        forall|i: int| 0 <= i < input.len() ==> row(log, stamps(index)[i], #[trigger] input[i]),
    ensures canonical(log, index, input),
{
    let rows = stamps(index);
    let xs = log.entries();
    rows.to_set_ensures();
    assert forall|i: int, j: int| 0 <= i < j < input.len() implies
        (#[trigger] input[i]).0.id != (#[trigger] input[j]).0.id by {
        assert(row(log, rows[i], input[i]));
        assert(row(log, rows[j], input[j]));
        assert(later(rows[j], rows[i]));
        pair(rows[i], rows[i]);
    }
    assert forall|i: int| 0 <= i < xs.len() && structural(#[trigger] xs[i])
        implies input.contains((xs[i], active(log, xs[i].id))) by {
        let p = stamp(xs[i]);
        assert(found(xs, p));
        assert(index.contains(p));
        assert(rows.contains(p));
        let j = rows.index_of(p);
        assert(rows[j] == p);
        assert(row(log, rows[j], input[j]));
        assert(log.index()[xs[i].id] == i);
        assert(input[j] == (xs[i], active(log, xs[i].id)));
    }
}

pub(crate) proof fn connect(log: &Log, groups: &UndoState, index: Set<Stamp>)
    requires indexed(log), holds(log, groups), exact(log, index), sorted(index, stamps(index)),
    ensures covered(log, index), canonical(log, index, events(log, groups, stamps(index))),
{
    complete(log, index);
    let rows = stamps(index);
    let input = events(log, groups, rows);
    rows.to_set_ensures();
    assert forall|i: int| 0 <= i < input.len() implies row(log, rows[i], #[trigger] input[i]) by {
        let p = rows[i];
        assert(rows.contains(p));
        assert(index.contains(p));
        let op = log.entries()[log.index()[p.1] as int];
        assert(stamp(op) == p);
        assert(input[i] == (op, !groups.inactive(op.id)));
        agrees(log, groups, op.id);
    }
    membership(log, index, input);
}

pub(crate) proof fn from_ready(log: &Log, effects: &Effects, index: Set<Stamp>)
    requires document_effects::ready(log, effects), exact(log, index), sorted(index, stamps(index)),
    ensures covered(log, index), canonical(log, index, events(log, &effects.undone, stamps(index))),
{
    connect(log, &effects.undone, index);
}
}
