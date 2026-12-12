use crate::element::{ElementId, OperationId, TextOperation};
use crate::historical::observed;
use crate::replica_walk::keys;
use crate::run_map::Runs;
use crate::state::TextState;
use crate::undo_history::Records;
use crate::undo_live::ready;
use crate::undo_log::{Log, prefix};
use crate::undo_output::{display, shown};
use crate::undo_snapshot::{content, includes};
use vstd::prelude::*;

verus! {
// A rendered head trusts its runs and marks. A saved revision additionally
// checks the corresponding replacement IDs against its committed prefix.
pub(crate) open spec fn known(m: Runs, xs: Records) -> bool {
    forall|k: ElementId| #[trigger] m.contains_key(k) ==> {
        &&& observed(xs, xs.len() as int, m[k].first.insertion)
        &&& forall|id: OperationId| #[trigger] m[k].deletions@.contains(id) ==>
            observed(xs, xs.len() as int, id)
    }
}

proof fn agree(m: Runs, all: Seq<ElementId>, xs: Records, n: int)
    requires known(m, xs), all.to_set() == m.dom(), 0 <= n <= all.len(),
    ensures display(m, all, xs, n) == content(m, all, xs, n),
    decreases n,
{
    if n > 0 {
        agree(m, all, xs, n-1);
        let k = all[n-1];
        assert(all.to_set().contains(k));
        assert(m.contains_key(k));
        assert(shown(xs, m[k]) == includes(xs, m[k]));
    }
}

fn head(log: &Log, state: &TextState) -> (out: String)
    requires ready(log, state), known(state.union.runs@, log.entries()),
    ensures ({
        let u = &state.union;
        let all = keys(u.runs@, u.roots@);
        out@ == content(u.runs@, all, log.entries(), all.len() as int)
    }),
{
    let u = &state.union;
    proof {
        let xs = log.entries();
        let all = keys(u.runs@, u.roots@);
        assert(xs.take(xs.len() as int) =~= xs);
        prefix(log, xs);
        crate::undo_agreement::flags(xs, &state.undone_groups);
        crate::tail_index::entries(u.runs@, u.roots@, &state.undone_groups, u.order@);
        crate::undo_output::exact(u.runs@, u.roots@, u.order@, &state.undone_groups, xs, all.len() as int);
        crate::replica_walk::complete(u.runs@, u.roots@);
        agree(u.runs@, all, xs, all.len() as int);
    }
    crate::reindex::head_text(&u.runs, &u.order)
}

// The saved length still identifies the old view after any number of
// successful writes, duplicates and conflicting deliveries.
fn revisit(log: &mut Log, state: &mut TextState, ops: &[TextOperation]) -> (out: (String, String))
    requires ready(old(log), old(state)), known(old(state).union.runs@, old(log).entries()),
        forall|i: int| 0 <= i < ops.len() ==> (#[trigger] ops@[i]).edit is SetUndone,
    ensures ready(final(log), final(state)), out.0@ == out.1@,
{
    let saved = log.records().len();
    let before = head(log, state);
    let _now = crate::undo_replay::replay(log, state, ops);
    let u = &state.union;
    let earlier = crate::undo_snapshot::read(&u.runs, &u.roots, &state.undone_groups, log, saved);
    (before, earlier)
}
}
