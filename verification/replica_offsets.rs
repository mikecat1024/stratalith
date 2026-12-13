use crate::element::ElementId;
use crate::run_map::{Runs, layout};
use crate::visible::{begin, indexed, length, sorted};
use vstd::prelude::*;

verus! {
pub(crate) type Show = spec_fn(ElementId) -> bool;

pub(crate) open spec fn count(m: Runs, keys: Seq<ElementId>, show: Show, n: int) -> nat
    decreases n,
{
    if n <= 0 { 0 } else {
        let k = keys[n - 1];
        count(m, keys, show, n - 1) + if show(k) { m[k].len as nat } else { 0nat }
    }
}

pub(crate) open spec fn correct(
    m: Runs, keys: Seq<ElementId>, show: Show, order: Seq<(ElementId, usize)>,
) -> bool {
    &&& order.len() <= keys.len()
    &&& indexed(order)
    &&& length(order) == count(m, keys, show, order.len() as int)
    &&& forall|i: int| 0 <= i < order.len() ==>
        (#[trigger] order[i]).0 == keys[i] && order[i].1 == count(m, keys, show, i + 1)
}

pub(crate) proof fn monotone(m: Runs, keys: Seq<ElementId>, show: Show, i: int, n: int)
    requires 0 <= i <= n <= keys.len(),
    ensures count(m, keys, show, i) <= count(m, keys, show, n),
    decreases n - i,
{
    if i < n { monotone(m, keys, show, i, n - 1); }
}

pub(crate) proof fn room(m: Runs, keys: Seq<ElementId>, show: Show, i: int)
    requires 0 <= i < keys.len(), count(m, keys, show, keys.len() as int) <= usize::MAX,
    ensures count(m, keys, show, i + 1) <= usize::MAX,
{
    monotone(m, keys, show, i + 1, keys.len() as int);
}

pub(crate) proof fn extend(
    m: Runs, keys: Seq<ElementId>, show: Show,
    order: Seq<(ElementId, usize)>, next: Seq<(ElementId, usize)>,
)
    requires
        layout(m), correct(m, keys, show, order), order.len() < keys.len(),
        m.contains_key(keys[order.len() as int]),
        count(m, keys, show, order.len() as int + 1) <= usize::MAX,
        sorted(next),
        next == order.push((keys[order.len() as int], count(m, keys, show, order.len() as int + 1) as usize)),
    ensures correct(m, keys, show, next),
{
    let n = order.len() as int;
    let k = keys[n];
    assert(crate::run::valid(k, m[k]));
    assert(begin(next, n) == length(order));
    assert(next[n].1 - begin(next, n) == if show(k) { m[k].len as int } else { 0int });
    assert forall|i: int| 0 <= i < next.len() implies
        (#[trigger] next[i]).0.character + (next[i].1 - begin(next, i)) <= u32::MAX as int + 1 by {
        if i < n {
            assert(next[i] == order[i]);
            assert(begin(next, i) == begin(order, i));
        }
    }
    assert forall|i: int| 0 <= i < next.len() implies
        (#[trigger] next[i]).0 == keys[i] && next[i].1 == count(m, keys, show, i + 1) by {
        if i < n { assert(next[i] == order[i]); }
    }
}
}
