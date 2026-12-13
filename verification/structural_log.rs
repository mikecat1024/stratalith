use crate::{
    DocumentOperation, OperationId, document_log::{Log, indexed},
    replay_layout::{scan::covered, structural_index::{record, structural}},
};
use std::collections::BTreeSet;
use vstd::{prelude::*, std_specs::btree::btree_set_wf};

verus! {
type Stamp = (u64, OperationId);

pub(crate) open spec fn stamp(op: DocumentOperation) -> Stamp {
    (op.id.sequence, op.id)
}

pub(crate) open spec fn found(xs: Seq<DocumentOperation>, p: Stamp) -> bool {
    exists|i: int| 0 <= i < xs.len() && structural(#[trigger] xs[i]) && stamp(xs[i]) == p
}

// Both directions matter. A scan must neither lose a structural patch
// nor replay it under a different sequence number.
pub(crate) open spec fn exact(log: &Log, index: Set<Stamp>) -> bool {
    forall|p: Stamp| #[trigger] index.contains(p) == found(log.entries(), p)
}

pub(crate) proof fn complete(log: &Log, index: Set<Stamp>)
    requires indexed(log), exact(log, index),
    ensures covered(log, index),
        forall|p: Stamp| #[trigger] index.contains(p) ==> {
            let op = log.entries()[log.index()[p.1] as int];
            structural(op) && stamp(op) == p
        },
{
    let xs = log.entries();
    assert forall|p: Stamp| #[trigger] index.contains(p) implies {
        let op = xs[log.index()[p.1] as int];
        log.index().contains_key(p.1) && structural(op) && stamp(op) == p
    } by {
        assert(found(xs, p));
        let i = choose|i: int| 0 <= i < xs.len() && structural(#[trigger] xs[i]) && stamp(xs[i]) == p;
        assert(xs[i].id == p.1);
        assert(log.index()[p.1] == i);
    }
}

pub(crate) proof fn empty(log: &Log)
    requires log.entries().len() == 0,
    ensures exact(log, Set::empty()),
{
    assert forall|p: Stamp| !#[trigger] found(log.entries(), p) by {}
}

pub(crate) fn new() -> (r: (Log, BTreeSet<Stamp>))
    ensures
        indexed(&r.0), r.0.entries().len() == 0, btree_set_wf(&r.1), r.1@ == Set::empty(),
        exact(&r.0, r.1@), covered(&r.0, r.1@),
{
    let log = Log::default();
    let index = BTreeSet::new();
    proof {
        empty(&log);
        complete(&log, index@);
    }
    (log, index)
}

proof fn extend(xs: Seq<DocumentOperation>, op: DocumentOperation, p: Stamp)
    ensures found(xs.push(op), p) == (found(xs, p) || (structural(op) && stamp(op) == p)),
{
    let ys = xs.push(op);
    if found(ys, p) {
        let i = choose|i: int| 0 <= i < ys.len() && structural(#[trigger] ys[i]) && stamp(ys[i]) == p;
        if i < xs.len() {
            assert(xs[i] == ys[i]);
            assert(found(xs, p));
        } else {
            assert(ys[i] == op);
        }
    }
    if found(xs, p) {
        let i = choose|i: int| 0 <= i < xs.len() && structural(#[trigger] xs[i]) && stamp(xs[i]) == p;
        assert(ys[i] == xs[i]);
        assert(found(ys, p));
    }
    if structural(op) && stamp(op) == p {
        assert(ys[xs.len() as int] == op);
        assert(found(ys, p));
    }
}

// A committed copy need only agree on the ID and the structural test.
// In particular a SetUndone record can carry a cloned vector of targets.
pub(crate) fn append(log: &Log, next: &Log, index: &mut BTreeSet<Stamp>, op: &DocumentOperation)
    requires
        indexed(log), exact(log, old(index)@), btree_set_wf(old(index)),
        indexed(next), next.entries() == log.entries().push(next.entries().last()),
        next.entries().last().id == op.id, structural(next.entries().last()) == structural(*op),
    ensures
        btree_set_wf(final(index)), exact(next, final(index)@), covered(next, final(index)@),
        !structural(*op) ==> final(index)@ == old(index)@,
{
    record(index, op);
    proof {
        assert forall|p: Stamp| #[trigger] index@.contains(p) == found(next.entries(), p) by {
            extend(log.entries(), next.entries().last(), p);
            assert(old(index)@.contains(p) == found(log.entries(), p));
        }
        complete(next, index@);
    }
}
}
