use crate::admission_lookup::agreement;
use crate::admission_record::references;
use crate::element::{ElementId, OperationId, TextEdit, TextOperation, expand, valid};
use crate::first_success::{anchor, inserted};
use crate::registration::covered;
use crate::registration_history::Log;
use crate::run_map::Runs;
use crate::undo::UndoneGroups;
use vstd::prelude::*;

verus! {
type Groups = UndoneGroups<OperationId, (u64, OperationId)>;

pub(crate) open spec fn present(log: Log, id: ElementId) -> bool {
    log.contains_key(id.insertion) && id.character < inserted(log[id.insertion]).len()
}

pub(crate) open spec fn accepts(log: Log, op: TextOperation) -> bool {
    &&& !log.contains_key(op.id)
    &&& match op.edit {
        TextEdit::Replace { deletes, .. } => {
            let ids = expand(deletes@);
            &&& inserted(op).len() <= u32::MAX as int + 1
            &&& anchor(op).is_some() ==> present(log, anchor(op).unwrap())
            &&& valid(deletes@)
            &&& forall|i: int| 0 <= i < ids.len() ==> present(log, #[trigger] ids[i])
        },
        _ => false,
    }
}

pub(crate) proof fn corresponds(
    m: Runs, log: Log, index: Map<OperationId, usize>, op: TextOperation,
)
    requires agreement(m, log, index),
    ensures accepts(log, op) == (!index.contains_key(op.id) && references(m, op)),
{
    if let TextEdit::Replace { deletes, .. } = op.edit {
        let ids = expand(deletes@);
        assert forall|i: int| 0 <= i < ids.len() implies
            present(log, #[trigger] ids[i]) == covered(m, ids[i]) by {}
    }
}

// For tail insertions the last ID advances even when the new group is hidden.
pub(crate) open spec fn forecast<'a>(
    ops: Seq<&'a TextOperation>, groups: &Groups, n: int,
) -> (Log, Option<ElementId>, Seq<char>, Seq<&'a TextOperation>)
    decreases n,
{
    if n <= 0 {
        (Log::empty(), None, seq![], seq![])
    } else {
        let prior = forecast(ops, groups, n - 1);
        let op = ops[n - 1];
        if !accepts(prior.0, *op) {
            prior
        } else {
            let s = inserted(*op);
            let last = if s.len() == 0 { prior.1 } else {
                Some(ElementId { insertion: op.id, character: (s.len() - 1) as u32 })
            };
            let text = if groups.inactive(op.id) { prior.2 } else { prior.2 + s };
            (prior.0.insert(op.id, *op), last, text, prior.3.push(op))
        }
    }
}

pub(crate) open spec fn planned(ops: Seq<&TextOperation>, groups: &Groups) -> bool {
    forall|i: int| #![trigger ops[i]] 0 <= i < ops.len() ==> {
        let op = *ops[i];
        let prior = forecast(ops, groups, i);
        match op.edit {
            TextEdit::Replace { deletes, .. } => accepts(prior.0, op) ==>
                deletes@.len() == 0 && inserted(op).len() > 0 && anchor(op) == prior.1,
            _ => false,
        }
    }
}

pub(crate) proof fn bound(ops: Seq<&TextOperation>, groups: &Groups, i: int, n: int)
    requires 0 <= i <= n <= ops.len(),
    ensures forecast(ops, groups, i).2.len() <= forecast(ops, groups, n).2.len(),
    decreases n - i,
{
    hide(accepts);
    if i < n { bound(ops, groups, i, n - 1); }
}
}
