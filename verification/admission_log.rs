use crate::admission_lookup::{agreement, matching};
use crate::element::{ElementId, OperationId, TextOperation};
use crate::first_success::{anchor, inserted};
use crate::registration::{covered, fresh};
use crate::registration_history::{Log, causal};
use crate::run_map::{Runs, layout, owner};
use vstd::prelude::*;

verus! {
pub(crate) proof fn fresh_id(m: Runs, log: Log, index: Map<OperationId, usize>, id: OperationId)
    requires layout(m), agreement(m, log, index), !index.contains_key(id),
    ensures fresh(m, id),
{
    assert forall|k: ElementId| #[trigger] m.contains_key(k) implies k.insertion != id by {
        assert(crate::run::valid(k, m[k]));
        assert(owner(m, k, k));
        assert(covered(m, k));
        matching(m, log, index, k);
    }
}

pub(crate) proof fn extend(
    records: Seq<&TextOperation>, index: Map<OperationId, usize>, log: Log,
    op: &TextOperation, m: Runs, b: Runs,
)
    requires causal(records, index, log), agreement(m, log, index),
        !index.contains_key(op.id), records.len() <= usize::MAX,
        inserted(*op).len() <= u32::MAX as int + 1,
        anchor(*op).is_some() ==> covered(m, anchor(*op).unwrap()),
        forall|id: ElementId| #[trigger] covered(b, id) == (covered(m, id)
            || (id.insertion == op.id && id.character < inserted(*op).len())),
    ensures causal(records.push(op), index.insert(op.id, records.len() as usize), log.insert(op.id, *op)),
        agreement(b, log.insert(op.id, *op), index.insert(op.id, records.len() as usize)),
{
    let next = index.insert(op.id, records.len() as usize);
    let updated = log.insert(op.id, *op);
    assert(next.dom() =~= updated.dom());
    if let Some(id) = anchor(*op) {
        matching(m, log, index, id);
        assert(index.contains_key(id.insertion));
        assert(index[id.insertion] < records.len());
    }
    assert(causal(records.push(op), next, updated));
    assert forall|id: ElementId| #[trigger] covered(b, id) == (updated.contains_key(id.insertion)
        && id.character < inserted(updated[id.insertion]).len()) by {
        if id.insertion == op.id { assert(!covered(m, id)); }
    }
}
}
