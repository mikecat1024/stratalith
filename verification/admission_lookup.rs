use crate::element::{ElementId, OperationId};
use crate::first_success::inserted;
use crate::registration::covered;
use crate::registration_history::Log;
use crate::run::Run;
use crate::run_map::Runs;
use std::collections::BTreeMap;
use vstd::prelude::*;

verus! {
type Tree = BTreeMap<ElementId, Run>;
type Entry = Option<(ElementId, usize)>;

// Admission also queries IDs that are missing or beyond an insertion's end.
#[verifier::prophetic]
pub(crate) open spec fn lookup<F: Fn(&Tree, ElementId) -> Entry>(read: F) -> bool {
    crate::mark_bounds::search(read)
}

// Splitting and marking can change the runs without changing scalar coverage.
pub(crate) open spec fn agreement(m: Runs, log: Log, index: Map<OperationId, usize>) -> bool {
    &&& index.dom() == log.dom()
    &&& forall|id: ElementId| #[trigger] covered(m, id) == (log.contains_key(id.insertion)
        && id.character < inserted(log[id.insertion]).len())
}

pub(crate) proof fn matching(m: Runs, log: Log, index: Map<OperationId, usize>, id: ElementId)
    requires agreement(m, log, index),
    ensures covered(m, id) == (index.contains_key(id.insertion)
        && id.character < inserted(log[id.insertion]).len()),
{}
}
