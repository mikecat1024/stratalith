use crate::element::{OperationId, TextEdit, TextOperation};
use crate::undo_log::{self, Log, indexed};
use crate::undo_update::{Groups, targets};
use crate::undo_history;
use vstd::{prelude::*, std_specs::cmp::PartialEqSpec};

verus! {
pub(crate) open spec fn replacement(op: TextOperation, text: Seq<char>) -> bool {
    op.edit matches TextEdit::Replace { text: s, .. } && s@ == text
}

pub(crate) open spec fn insert(op: TextOperation, text: Seq<char>) -> bool {
    op.edit matches TextEdit::Replace { insert_after: None, deletes, text: s }
        && deletes@.len() == 0 && s@ == text
}

pub(crate) proof fn committed(
    log: &Log, next: &Log, groups: &Groups, op: TextOperation, text: Seq<char>,
)
    requires
        indexed(log), log.entries().len() == 0, replacement(op, text),
        log.appended(next, op.id, &op), next.valid(),
        forall|key: OperationId| #[trigger] groups.latest(key) == None,
    ensures
        indexed(next), next.entries().last().eq_spec(&op),
        replacement(next.entries().last(), text),
        insert(op, text) ==> insert(next.entries().last(), text),
        next.entries().last().id == op.id, next.entries().last().timestamp == op.timestamp,
        undo_history::holds(next.entries(), next.entries().len() as int, groups),
{
    undo_log::committed(log, next, op);
    let xs = next.entries();
    assert(xs[0] == xs.last());
    assert(targets(xs[0]).len() == 0);
    undo_history::start(xs, groups);
    undo_history::advance(xs, 0, groups, groups);
}
}
