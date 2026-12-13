use crate::admission::{ApplyError, decision};
use crate::admission_check::{accepted, validate};
use crate::admission_lookup::{agreement, lookup};
use crate::admission_spans::expanded;
use crate::element::{self, ElementId, OperationId, TextEdit, TextOperation};
use crate::record_index::{self, Admission};
use crate::registration::covered;
use crate::registration_history::Log;
use crate::run::Run;
use crate::run_map::{Runs, layout};
use std::collections::BTreeMap;
use vstd::{prelude::*, std_specs::btree::btree_map_wf, std_specs::cmp::PartialEqSpec};

verus! {
type Tree = BTreeMap<ElementId, Run>;
type Entry = Option<(ElementId, usize)>;
type Index = Map<OperationId, usize>;

pub(crate) open spec fn eligible(m: Runs, op: TextOperation) -> bool {
    match op.edit {
        TextEdit::Replace { insert_after, deletes, text } => accepted(m, insert_after, deletes@, text@.len()),
        _ => false,
    }
}

pub(crate) open spec fn references(m: Runs, op: TextOperation) -> bool {
    match op.edit {
        TextEdit::Replace { insert_after, deletes, text } => {
            let ids = element::expand(deletes@);
            &&& text@.len() <= u32::MAX as int + 1
            &&& text@.len() > 0 && insert_after.is_some() ==> covered(m, insert_after.unwrap())
            &&& element::valid(deletes@)
            &&& forall|i: int| 0 <= i < ids.len() ==> covered(m, #[trigger] ids[i])
        },
        _ => false,
    }
}

pub(crate) proof fn exact(m: Runs, log: Log, index: Index, op: TextOperation)
    requires agreement(m, log, index),
    ensures eligible(m, op) == references(m, op),
{
    if let TextEdit::Replace { deletes, .. } = op.edit {
        if element::valid(deletes@) { expanded(m, log, index, deletes@); }
    }
}

pub(crate) open spec fn outcome(m: Runs, index: Index, op: TextOperation) -> Result<(), ApplyError> {
    match op.edit {
        TextEdit::Replace { insert_after, deletes, text } => match decision(op.id, insert_after, deletes@,
            text@.len(), |id| covered(m, id), |k| index.contains_key(k)) {
            Ok(_) => Ok(()),
            Err(e) => Err(e),
        },
        _ => Err(ApplyError::ConflictingOperation(op.id)),
    }
}

pub(crate) open spec fn classified(
    m: Runs, index: Index, records: Seq<&TextOperation>, op: TextOperation, result: Admission<ApplyError>,
) -> bool {
    match result {
        Admission::Duplicate => index.contains_key(op.id) && records[index[op.id] as int].eq_spec(&op),
        Admission::Conflict => index.contains_key(op.id) && !records[index[op.id] as int].eq_spec(&op),
        Admission::Attempted(r) => !index.contains_key(op.id) && r == outcome(m, index, op)
            && (r.is_ok() == eligible(m, op)),
    }
}

// The operation log runs a callback only for a previously uncommitted ID.
// This harness includes the validation part of that callback.
pub(crate) fn inspect<F: Fn(&Tree, ElementId) -> Entry + Copy>(
    runs: &Tree, index: &BTreeMap<OperationId, usize>, records: &[&TextOperation],
    read: F, op: &TextOperation,
) -> (result: Admission<ApplyError>)
    requires btree_map_wf(runs), layout(runs@), lookup(read),
        record_index::valid(index, records.len() as int), op.edit is Replace,
    ensures classified(runs@, index@, records@, *op, result),
{
    let existing = record_index::lookup(index, records, &op.id);
    let result = record_index::apply_new(existing, &op, || -> (v: Result<(), ApplyError>)
        requires btree_map_wf(runs), layout(runs@), lookup(read),
            record_index::valid(index, records.len() as int), op.edit is Replace,
        ensures v == outcome(runs@, index@, *op), v.is_ok() == eligible(runs@, *op),
    {
        if let TextEdit::Replace { insert_after, deletes, text } = &op.edit {
            validate(runs, index, records, read, op.id, *insert_after, deletes, text)?;
            Ok(())
        } else {
            proof { assert(false); }
            Err(ApplyError::ConflictingOperation(op.id))
        }
    });
    result
}
}
