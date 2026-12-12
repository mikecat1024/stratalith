use crate::element::ElementId;
use crate::replica_offsets::{Show, correct, count};
use crate::run_map::{Runs, layout};
use crate::tail_record::Order;
use crate::visible::{begin, length, sorted};
use vstd::prelude::*;

verus! {
pub(crate) open spec fn row(m: Runs, order: Order, show: Show, i: int) -> bool {
    let k = order[i].0;
    m.contains_key(k) && order[i].1 == begin(order, i) + if show(k) { m[k].len as int } else { 0int }
}

proof fn cumulative(m: Runs, all: Seq<ElementId>, order: Order, show: Show, n: int)
    requires 0 <= n <= order.len() == all.len(),
        forall|i: int| 0 <= i < order.len() ==>
            (#[trigger] order[i]).0 == all[i] && row(m, order, show, i),
    ensures begin(order, n) == count(m, all, show, n),
    decreases n,
{
    if n > 0 {
        cumulative(m, all, order, show, n - 1);
        assert(order[n - 1].0 == all[n - 1]);
    }
}

pub(crate) proof fn assemble(m: Runs, all: Seq<ElementId>, order: Order, show: Show)
    requires layout(m), sorted(order), order.len() == all.len(),
        forall|i: int| 0 <= i < order.len() ==>
            (#[trigger] order[i]).0 == all[i] && row(m, order, show, i),
    ensures correct(m, all, show, order),
{
    assert forall|i: int| 0 <= i < order.len() implies
        (#[trigger] order[i]).0.character + (order[i].1 - begin(order, i)) <= u32::MAX as int + 1 by {
        let k = order[i].0;
        assert(m.contains_key(k));
        assert(crate::run::valid(k, m[k]));
    }
    assert forall|i: int| 0 <= i < order.len() implies
        (#[trigger] order[i]).0 == all[i] && order[i].1 == count(m, all, show, i + 1) by {
        cumulative(m, all, order, show, i + 1);
    }
    cumulative(m, all, order, show, order.len() as int);
    assert(length(order) == begin(order, order.len() as int));
}
}

verus! {
pub(crate) proof fn extract(m: Runs, all: Seq<ElementId>, order: Order, show: Show, i: int)
    requires correct(m, all, show, order), 0 <= i < order.len(), m.contains_key(order[i].0),
    ensures row(m, order, show, i),
{
    assert(order[i].0 == all[i]);
    if i > 0 { assert(order[i - 1].1 == count(m, all, show, i)); }
    assert(begin(order, i) == count(m, all, show, i));
    assert(order[i].1 == count(m, all, show, i + 1));
}
}
