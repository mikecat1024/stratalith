use crate::attachment::forest;
use crate::element::{ElementId, OperationId, TextOperation};
use crate::membership::restore;
use crate::replica_capacity::{representable, within_limit};
use crate::run::Run;
use crate::undo_history::{Records, consistent, greatest, holds, issued};
use crate::undo_order::pair;
use crate::undo_update::{Groups, Write, targets, write};
use std::collections::BTreeMap;
use vstd::{prelude::*, std_specs::btree::btree_map_wf};

verus! {
pub(crate) open spec fn hidden(xs: Records, id: OperationId) -> bool {
    exists|w: Write| w.1 && #[trigger] greatest(xs, xs.len() as int, id, Some(w))
}

pub(crate) proof fn unique(xs: Records, id: OperationId, a: Option<Write>, b: Option<Write>)
    requires consistent(xs), greatest(xs, xs.len() as int, id, a), greatest(xs, xs.len() as int, id, b),
    ensures a == b,
{
    let n = xs.len() as int;
    if a.is_some() || b.is_some() {
        assert(a.is_some() && b.is_some());
        let x = a.unwrap();
        let y = b.unwrap();
        pair(x.0, y.0);
        assert(x.0 == y.0);
        let i = choose|i: int| 0 <= i < n && targets(#[trigger] xs[i]).contains(id) && write(xs[i]) == x;
        let j = choose|j: int| 0 <= j < n && targets(#[trigger] xs[j]).contains(id) && write(xs[j]) == y;
        assert(xs[i].edit is SetUndone && xs[j].edit is SetUndone);
    }
}

pub(crate) proof fn flags(xs: Records, g: &Groups)
    requires consistent(xs), holds(xs, xs.len() as int, g),
    ensures forall|id: OperationId| #[trigger] g.inactive(id) == hidden(xs, id),
{
    assert forall|id: OperationId| #[trigger] g.inactive(id) == hidden(xs, id) by {
        if hidden(xs, id) {
            let w = choose|w: Write| w.1 && #[trigger] greatest(xs, xs.len() as int, id, Some(w));
            unique(xs, id, g.latest(id), Some(w));
        }
        if g.inactive(id) {
            let w = g.latest(id).unwrap();
            assert(greatest(xs, xs.len() as int, id, Some(w)));
        }
    }
}

pub(crate) open spec fn same_updates(xs: Records, ys: Records) -> bool {
    forall|id: OperationId, w: Write| #[trigger] issued(xs, xs.len() as int, id, w)
        == #[trigger] issued(ys, ys.len() as int, id, w)
}

pub(crate) proof fn agree(xs: Records, ys: Records, a: &Groups, b: &Groups)
    requires consistent(xs), same_updates(xs, ys),
        holds(xs, xs.len() as int, a), holds(ys, ys.len() as int, b),
    ensures forall|id: OperationId| #[trigger] a.latest(id) == b.latest(id),
        forall|id: OperationId| #[trigger] a.inactive(id) == b.inactive(id),
{
    assert forall|id: OperationId| #[trigger] a.latest(id) == b.latest(id) by {
        let best = b.latest(id);
        assert(greatest(ys, ys.len() as int, id, best));
        assert forall|w: Write| #[trigger] issued(xs, xs.len() as int, id, w) implies
            best.is_some() && !crate::undo_order::later(w.0, best.unwrap().0) by {
            assert(issued(ys, ys.len() as int, id, w));
        }
        unique(xs, id, a.latest(id), best);
    }
}

// Both histories act on the same forest. They may repeat or permute writes.
// Rebuilding the current index uses insertion and deletion groups alike.
fn compare(
    runs: &BTreeMap<ElementId, Run>, roots: &[ElementId], xs: &[TextOperation], ys: &[TextOperation],
) -> (out: (String, String))
    requires btree_map_wf(runs), forest(runs@, roots@), within_limit(runs@),
        consistent(xs@), consistent(ys@), same_updates(xs@, ys@),
    ensures out.0@ == out.1@,
{
    let a = restore(xs);
    let b = restore(ys);
    proof {
        agree(xs@, ys@, &a, &b);
        representable(runs@, roots@, &a);
        crate::undo_render::equivalent(runs@, roots@, &a, &b);
    }
    (crate::head_query::read(runs, roots, &a), crate::head_query::read(runs, roots, &b))
}
}
