use crate::attachment::forest;
use crate::element::{ElementId, OperationId};
use crate::reindex::{current, rendered};
use crate::replica_lookup::{at, single};
use crate::replica_offsets::{Show, correct, count};
use crate::replica_walk::{complete, keys};
use crate::run_map::{Runs, layout, owner};
use crate::scalar_index::{self, visible};
use crate::scalar_text::{scalar, text, value};
use crate::undo::UndoneGroups;
use crate::visible::begin;
use vstd::prelude::*;

verus! {
type Groups = UndoneGroups<OperationId, (u64, OperationId)>;
type Order = Seq<(ElementId, usize)>;

// Each nonempty interval in the cumulative index contributes a whole run.
proof fn prefix(m: Runs, all: Seq<ElementId>, show: Show, order: Order, n: int)
    requires layout(m), all.to_set() == m.dom(), correct(m, all, show, order), 0 <= n <= order.len(),
    ensures rendered(m, order, n).len() == count(m, all, show, n),
        forall|pos: int, id: ElementId| 0 <= pos < rendered(m, order, n).len()
            && #[trigger] at(m, all, show, pos, id) ==> rendered(m, order, n)[pos] == scalar(m, id),
    decreases n,
{
    if n == 0 { return; }
    let i = n - 1;
    prefix(m, all, show, order, i);
    let k = all[i];
    let start = count(m, all, show, i);
    let prior = rendered(m, order, i);
    let out = rendered(m, order, n);
    assert(all.to_set().contains(k));
    assert(m.contains_key(k));
    assert(crate::run::valid(k, m[k]));
    if i > 0 { assert(order[i - 1].1 == start); }
    assert(begin(order, i) == start);
    assert(order[i].0 == k && order[i].1 == count(m, all, show, n));
    if !show(k) {
        assert(out == prior);
        return;
    }
    assert(out == prior + m[k].text@);
    assert forall|pos: int, id: ElementId| 0 <= pos < out.len()
        && #[trigger] at(m, all, show, pos, id) implies out[pos] == scalar(m, id) by {
        if pos < start {
            assert(out[pos] == prior[pos]);
        } else {
            let local = pos - start;
            assert(0 <= local < m[k].len);
            let actual = ElementId { insertion: k.insertion, character: (k.character + local) as u32 };
            assert(owner(m, k, actual));
            assert(at(m, all, show, pos, actual));
            single(m, all, show, pos, id, actual);
            value(m, k, id);
            assert(out[pos] == m[k].text@[local]);
        }
    }
}

pub(crate) proof fn exact(m: Runs, roots: Seq<ElementId>, groups: &Groups, order: Order)
    requires forest(m, roots), correct(m, keys(m, roots), current(m, groups), order),
        order.len() == keys(m, roots).len(),
    ensures rendered(m, order, order.len() as int) == text(m, roots, groups),
{
    complete(m, roots);
    scalar_index::exact(m, roots, groups);
    let all = keys(m, roots);
    let show = current(m, groups);
    let ids = visible(m, roots, groups);
    let out = rendered(m, order, order.len() as int);
    prefix(m, all, show, order, order.len() as int);
    assert forall|pos: int| 0 <= pos < out.len() implies
        #[trigger] out[pos] == text(m, roots, groups)[pos] by {
        assert(at(m, all, show, pos, ids[pos]));
    }
    assert(out =~= text(m, roots, groups));
}
}
