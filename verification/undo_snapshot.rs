use crate::attachment::forest;
use crate::element::{ElementId, OperationId};
use crate::historical::{enabled_at, selected, shown};
use crate::past_text::{render, rendered};
use crate::replica_capacity::{representable, within_limit};
use crate::replica_walk::keys;
use crate::run::Run;
use crate::run_map::{Runs, layout};
use crate::undo_history::Records;
use crate::undo_log::{Log, indexed, snapshot};
use crate::undo_update::Groups;
use std::collections::BTreeMap;
use vstd::{prelude::*, std_specs::btree::{btree_map_wf, btree_set_wf}};

verus! {
// Observe only edits admitted in the requested prefix. A deletion added
// later cannot hide an earlier insertion in a saved revision.
pub(crate) open spec fn includes(xs: Records, run: Run) -> bool {
    enabled_at(xs, run.first.insertion)
        && forall|id: OperationId| #[trigger] run.deletions@.contains(id) ==> !enabled_at(xs, id)
}

pub(crate) open spec fn content(m: Runs, all: Seq<ElementId>, xs: Records, n: int) -> Seq<char>
    decreases n,
{
    if n <= 0 { seq![] } else {
        let prior = content(m, all, xs, n-1);
        let run = m[all[n-1]];
        if includes(xs, run) { prior + run.text@ } else { prior }
    }
}

proof fn exact(
    m: Runs, all: Seq<ElementId>, order: Seq<(ElementId, usize)>,
    xs: Records, active: Set<OperationId>, n: int,
)
    requires selected(xs, active), 0 <= n <= all.len() == order.len(),
        forall|i: int| 0 <= i < order.len() ==> (#[trigger] order[i]).0 == all[i],
    ensures rendered(m, order, active, n) == content(m, all, xs, n),
    decreases n,
{
    if n > 0 {
        exact(m, all, order, xs, active, n-1);
        let run = m[all[n-1]];
        assert(order[n-1].0 == all[n-1]);
        assert(shown(active, run) == includes(xs, run));
    }
}

// Use the real head traversal and recompute visibility for the saved
// revision. No alignment of the two sets of visibility flags is needed.
pub(crate) fn read(
    runs: &BTreeMap<ElementId, Run>, roots: &[ElementId], head: &Groups, log: &Log, n: usize,
) -> (out: String)
    requires btree_map_wf(runs), forest(runs@, roots@), within_limit(runs@),
        head.well_formed(), indexed(log), n <= log.entries().len(),
    ensures ({
        let all = keys(runs@, roots@);
        out@ == content(runs@, all, log.entries().take(n as int), all.len() as int)
    }),
{
    let mut order = Vec::new();
    proof { representable(runs@, roots@, head); }
    crate::reindex::head(runs, roots, &mut order, head);
    let active = snapshot(log, n);
    proof {
        let all = keys(runs@, roots@);
        assert(layout(runs@));
        assert forall|i: int| 0 <= i < order.len() implies {
            &&& runs@.contains_key((#[trigger] order@[i]).0)
            &&& btree_set_wf(&runs@[order@[i].0].deletions)
        } by {
            assert(all.to_set().contains(all[i]));
            assert(crate::run::valid(all[i], runs@[all[i]]));
        }
        exact(runs@, all, order@, log.entries().take(n as int), active@, order.len() as int);
    }
    render(runs, &order, &active)
}
}
