use crate::{
    ApplyOutcome, DocumentEdit, DocumentOperation, OperationId,
    document_log::{Log, indexed}, document_patch::initial,
    document_trace::{State, Trace, step, trace, valid}, first_insert::written,
    replay_layout::structural_index::{affects_tree, changes_structure, structural},
    structural_log::{exact, found, stamp}, undo_update::Stamp,
};
use vstd::prelude::*;

verus! {
// The first insertion includes a placement. Later undo records can hide
// that patch but cannot add structural work to the replay.
pub(crate) proof fn singleton(log: &Log, id: OperationId, body: Seq<char>)
    requires
        indexed(log), log.entries().len() > 0, log.entries()[0].id == id,
        initial(log.entries()[0], body),
        forall|i: int| 0 < i < log.entries().len() ==> (#[trigger] log.entries()[i]).edit is SetUndone,
    ensures
        exact(log, set![(id.sequence, id)]),
        log.index().contains_key(id), log.index()[id] == 0,
{
    let xs = log.entries();
    if let DocumentEdit::Patch(edits) = xs[0].edit {
        assert(affects_tree(edits@[0]));
        assert(changes_structure(edits@));
    }
    assert(structural(xs[0]));
    assert(stamp(xs[0]) == (id.sequence, id));
    let index = set![(id.sequence, id)];
    assert forall|p: Stamp| #[trigger] index.contains(p) == found(xs, p) by {
        if found(xs, p) {
            let i = choose|i: int| 0 <= i < xs.len() && structural(#[trigger] xs[i]) && stamp(xs[i]) == p;
            if i > 0 { assert(xs[i].edit is SetUndone); }
            assert(i == 0);
        }
        if index.contains(p) {
            assert(stamp(xs[0]) == p);
            assert(found(xs, p));
        }
    }
}

// Duplicate deliveries and rejections leave the log untouched. A new
// delivery appends exactly one SetUndone record without editing the prefix.
proof fn reversals(start: State, xs: Seq<DocumentOperation>, run: Trace, n: int)
    requires trace(start, xs, run), start.0.entries().len() == 1, 0 <= n <= run.1.len(),
    ensures
        run.0[n].0.entries().len() > 0,
        run.0[n].0.entries()[0] == start.0.entries()[0],
        forall|i: int| 0 < i < run.0[n].0.entries().len() ==>
            (#[trigger] run.0[n].0.entries()[i]).edit is SetUndone,
    decreases n,
{
    if n == 0 { return; }
    reversals(start, xs, run, n-1);
    let before = run.0[n-1];
    let after = run.0[n];
    assert(step(before, after, xs[n-1], run.1[n-1]));
    if run.1[n-1] == Ok(ApplyOutcome::Applied) {
        let a = before.0.entries();
        let b = after.0.entries();
        assert(b == a.push(b.last()));
        assert(b.last().edit is SetUndone);
        assert(b[0] == a[0]);
        assert forall|i: int| 0 < i < b.len() implies (#[trigger] b[i]).edit is SetUndone by {
            if i < a.len() { assert(b[i] == a[i]); }
            else { assert(b[i] == b.last()); }
        }
    }
}

pub(crate) proof fn prefix(
    start: State, xs: Seq<DocumentOperation>, run: Trace, id: OperationId, body: Seq<char>, n: int,
)
    requires trace(start, xs, run), written(start, id, body), initial(start.0.entries()[0], body),
        0 <= n <= run.1.len(),
    ensures
        exact(&run.0[n].0, set![(id.sequence, id)]),
        run.0[n].0.entries().len() > 0, run.0[n].0.entries()[0] == start.0.entries()[0],
        run.0[n].0.index().contains_key(id), run.0[n].0.index()[id] == 0,
{
    reversals(start, xs, run, n);
    assert(valid(run.0[n]));
    singleton(&run.0[n].0, id, body);
}
}
