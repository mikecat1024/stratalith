use crate::element::ElementId;
use crate::replica_offsets::{Show, correct, count, monotone};
use crate::run_map::{Runs, layout, owner, unique_owner};
use crate::visible::{begin, represents};
use vstd::prelude::*;

verus! {
pub(crate) open spec fn at(
    m: Runs, keys: Seq<ElementId>, show: Show, pos: int, id: ElementId,
) -> bool {
    exists|i: int| 0 <= i < keys.len() && show(keys[i]) && #[trigger] owner(m, keys[i], id)
        && pos == count(m, keys, show, i) + id.character - keys[i].character
}

pub(crate) proof fn resolve(
    m: Runs, keys: Seq<ElementId>, show: Show, order: Seq<(ElementId, usize)>,
    pos: int, id: ElementId,
)
    requires layout(m), keys.to_set() == m.dom(), correct(m, keys, show, order),
        order.len() == keys.len(), represents(order, pos, id),
    ensures at(m, keys, show, pos, id),
{
    let i = choose|i: int| 0 <= i < order.len() && begin(order, i) <= pos < (#[trigger] order[i]).1
        && id.insertion == order[i].0.insertion
        && id.character == order[i].0.character + (pos - begin(order, i));
    let k = keys[i];
    assert(keys.to_set().contains(k));
    assert(m.contains_key(k));
    if i > 0 { assert(order[i - 1].1 == count(m, keys, show, i)); }
    assert(begin(order, i) == count(m, keys, show, i));
    // A hidden run has equal cumulative offsets at both ends.
    assert(show(k));
    assert(order[i].1 == begin(order, i) + m[k].len);
    assert(owner(m, k, id));
}

pub(crate) proof fn unique(
    m: Runs, keys: Seq<ElementId>, show: Show, pos: int, other: int, id: ElementId,
)
    requires layout(m), keys.no_duplicates(),
        at(m, keys, show, pos, id), at(m, keys, show, other, id),
    ensures pos == other,
{
    let i = choose|i: int| 0 <= i < keys.len() && show(keys[i]) && #[trigger] owner(m, keys[i], id)
        && pos == count(m, keys, show, i) + id.character - keys[i].character;
    let j = choose|j: int| 0 <= j < keys.len() && show(keys[j]) && #[trigger] owner(m, keys[j], id)
        && other == count(m, keys, show, j) + id.character - keys[j].character;
    unique_owner(m, keys[i], id);
    assert(keys[i] == keys[j]);
    assert(i == j);
}

pub(crate) proof fn present(
    m: Runs, keys: Seq<ElementId>, show: Show, k: ElementId, id: ElementId,
)
    requires layout(m), keys.to_set() == m.dom(), owner(m, k, id), show(k),
    ensures exists|pos: int| 0 <= pos < count(m, keys, show, keys.len() as int)
        && #[trigger] at(m, keys, show, pos, id),
{
    assert(keys.to_set().contains(k));
    assert(keys.contains(k));
    let i = choose|i: int| 0 <= i < keys.len() && keys[i] == k;
    let pos = count(m, keys, show, i) + id.character - k.character;
    assert(owner(m, keys[i], id));
    assert(at(m, keys, show, pos, id));
    assert(0 <= pos < count(m, keys, show, i + 1));
    monotone(m, keys, show, i + 1, keys.len() as int);
}

pub(crate) proof fn single(
    m: Runs, keys: Seq<ElementId>, show: Show, pos: int, a: ElementId, b: ElementId,
)
    requires layout(m), at(m, keys, show, pos, a), at(m, keys, show, pos, b),
    ensures a == b,
{
    let i = choose|i: int| 0 <= i < keys.len() && show(keys[i]) && #[trigger] owner(m, keys[i], a)
        && pos == count(m, keys, show, i) + a.character - keys[i].character;
    let j = choose|j: int| 0 <= j < keys.len() && show(keys[j]) && #[trigger] owner(m, keys[j], b)
        && pos == count(m, keys, show, j) + b.character - keys[j].character;
    assert(count(m, keys, show, i) <= pos < count(m, keys, show, i + 1));
    assert(count(m, keys, show, j) <= pos < count(m, keys, show, j + 1));
    if i < j { monotone(m, keys, show, i + 1, j); }
    if j < i { monotone(m, keys, show, j + 1, i); }
    assert(i == j);
}
}
