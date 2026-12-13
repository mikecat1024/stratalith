use crate::element::{OperationId, TextEdit, TextOperation};
use crate::undo::UndoneGroups;
use crate::undo_order::{later, pair};
use vstd::prelude::*;

verus! {
pub(crate) type Stamp = (u64, OperationId);
pub(crate) type Write = (Stamp, bool);
pub(crate) type Groups = UndoneGroups<OperationId, Stamp>;

pub(crate) open spec fn targets(op: TextOperation) -> Seq<OperationId> {
    match op.edit {
        TextEdit::SetUndone { targets, .. } => targets@,
        _ => seq![],
    }
}

pub(crate) open spec fn write(op: TextOperation) -> Write {
    ((op.timestamp, op.id), match op.edit {
        TextEdit::SetUndone { undone, .. } => undone,
        _ => false,
    })
}

pub(crate) open spec fn collision(old: Option<Write>, w: Write) -> bool {
    old.is_some() && old.unwrap().0 == w.0 && old.unwrap().1 != w.1
}

pub(crate) open spec fn select(old: Option<Write>, w: Write) -> Option<Write> {
    if old.is_none() || later(w.0, old.unwrap().0) { Some(w) } else { old }
}

// A target can occur more than once in the processed prefix.
pub(crate) open spec fn processed(
    start: &Groups, now: &Groups, ids: Seq<OperationId>, w: Write,
) -> bool {
    forall|id: OperationId| #![trigger now.latest(id)] {
        let prior = start.latest(id);
        if ids.contains(id) {
            &&& !collision(prior, w)
            &&& now.latest(id) == select(prior, w)
        } else { now.latest(id) == prior }
    }
}

pub(crate) open spec fn safe(start: &Groups, op: TextOperation) -> bool {
    forall|id: OperationId| #[trigger] targets(op).contains(id) ==> !collision(start.latest(id), write(op))
}

pub(crate) open spec fn stopped(start: &Groups, now: &Groups, op: TextOperation, i: int) -> bool {
    let ids = targets(op);
    &&& 0 <= i < ids.len()
    &&& processed(start, now, ids.take(i), write(op))
    &&& collision(start.latest(ids[i]), write(op))
}

pub(crate) proof fn advance(
    start: &Groups, before: &Groups, after: &Groups,
    op: TextOperation, i: int, failed: bool,
)
    requires 0 <= i < targets(op).len(),
        processed(start, before, targets(op).take(i), write(op)),
        ({
            let k = targets(op)[i];
            &&& failed == collision(before.latest(k), write(op))
            &&& after.latest(k) == select(before.latest(k), write(op))
            &&& forall|id: OperationId| id != k ==> #[trigger] after.latest(id) == before.latest(id)
        }),
    ensures failed ==> !safe(start, op) && stopped(start, after, op, i),
        !failed ==> processed(start, after, targets(op).take(i+1), write(op)),
{
    let ids = targets(op);
    let prefix = ids.take(i);
    let k = ids[i];
    let prior = start.latest(k);
    let w = write(op);
    pair(w.0, w.0);
    if prefix.contains(k) {
        assert(!collision(prior, w));
        assert(before.latest(k) == select(prior, w));
        assert(!failed);
        assert(after.latest(k) == before.latest(k));
    }
    if failed {
        assert(ids.contains(k));
        assert(after.latest(k) == before.latest(k));
        assert forall|id: OperationId| #[trigger] after.latest(id) == before.latest(id) by {}
    } else {
        assert(ids.take(i+1) =~= prefix.push(k));
        assert forall|id: OperationId| #![trigger after.latest(id)] {
            let v = start.latest(id);
            if ids.take(i+1).contains(id) {
                &&& !collision(v, w)
                &&& after.latest(id) == select(v, w)
            } else { after.latest(id) == v }
        } by {
            if ids.take(i+1).contains(id) {
                let j = ids.take(i+1).index_of(id);
                if j < i { assert(prefix[j] == id); }
            }
            if prefix.contains(id) { assert(ids.take(i+1)[prefix.index_of(id)] == id); }
            assert(ids.take(i+1)[i] == k);
            assert(ids.take(i+1).contains(id) == (prefix.contains(id) || id == k));
            if id != k { assert(after.latest(id) == before.latest(id)); }
        }
    }
}
}
