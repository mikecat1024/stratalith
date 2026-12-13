use crate::attachment::forest;
use crate::element::{ElementId, OperationId};
use crate::reindex::{current, rendered};
use crate::replica_walk::{complete, keys};
use crate::run::Run;
use crate::run_map::Runs;
use crate::tail_index::cached;
use crate::tail_record::Order;
use crate::undo_agreement::{flags, hidden, same_updates};
use crate::undo_history::{Records, consistent, greatest, holds, issued};
use crate::undo_update::{Groups, Write};
use vstd::prelude::*;

verus! {
proof fn transfer(xs: Records, ys: Records, id: OperationId)
    requires same_updates(xs, ys), hidden(xs, id),
    ensures hidden(ys, id),
{
    let w = choose|w: Write| w.1 && #[trigger] greatest(xs, xs.len() as int, id, Some(w));
    assert(issued(ys, ys.len() as int, id, w));
    assert forall|v: Write| #[trigger] issued(ys, ys.len() as int, id, v)
        implies !crate::undo_order::later(v.0, w.0) by {
        assert(issued(xs, xs.len() as int, id, v));
    }
    assert(greatest(ys, ys.len() as int, id, Some(w)));
}

pub(crate) proof fn membership(xs: Records, prediction: Records, groups: &Groups)
    requires consistent(xs), same_updates(xs, prediction), holds(xs, xs.len() as int, groups),
    ensures forall|id: OperationId| #[trigger] groups.inactive(id) == hidden(prediction, id),
{
    flags(xs, groups);
    assert forall|id: OperationId| #[trigger] groups.inactive(id) == hidden(prediction, id) by {
        if hidden(xs, id) { transfer(xs, prediction, id); }
        if hidden(prediction, id) { transfer(prediction, xs, id); }
    }
}

pub(crate) open spec fn shown(xs: Records, run: Run) -> bool {
    !hidden(xs, run.first.insertion)
        && forall|id: OperationId| #[trigger] run.deletions@.contains(id) ==> hidden(xs, id)
}

pub(crate) open spec fn display(m: Runs, all: Seq<ElementId>, xs: Records, n: int) -> Seq<char>
    decreases n,
{
    if n <= 0 { seq![] } else {
        let prior = display(m, all, xs, n-1);
        let run = m[all[n-1]];
        if shown(xs, run) { prior + run.text@ } else { prior }
    }
}

pub(crate) proof fn exact(
    m: Runs, roots: Seq<ElementId>, order: Order, groups: &Groups, xs: Records, n: int,
)
    requires forest(m, roots), cached(m, roots, groups, order), 0 <= n <= order.len(),
        forall|id: OperationId| #[trigger] groups.inactive(id) == hidden(xs, id),
    ensures rendered(m, order, n) == display(m, keys(m, roots), xs, n),
    decreases n,
{
    if n > 0 {
        exact(m, roots, order, groups, xs, n-1);
        let all = keys(m, roots);
        let k = order[n-1].0;
        complete(m, roots);
        assert(k == all[n-1]);
        assert(all.to_set().contains(k));
        assert(crate::run::valid(k, m[k]));
        crate::tail_rows::extract(m, all, order, current(m, groups), n-1);
        assert(current(m, groups)(k) == shown(xs, m[k]));
    }
}
}
