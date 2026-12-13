use crate::attachment::{forest, site};
use crate::element::{ElementId, ElementSpan, OperationId, expand, ids, valid};
use crate::reindex::current;
use crate::replica_walk::keys;
use crate::run_map::{Runs, owner};
use crate::tail_index::{cached, entries};
use crate::tail_record::Order;
use crate::tail_rows::extract;
use crate::tail_walk::parent;
use crate::undo::UndoneGroups;
use crate::visible::{begin, length, represents};
use vstd::prelude::*;

verus! {
type Groups = UndoneGroups<OperationId, (u64, OperationId)>;

pub(crate) open spec fn visible_last(m: Runs, roots: Seq<ElementId>, groups: &Groups) -> bool {
    parent(m, roots).is_some() && current(m, groups)(parent(m, roots).unwrap())
}

pub(crate) proof fn nonempty(m: Runs, roots: Seq<ElementId>, groups: &Groups, order: Order)
    requires forest(m, roots), cached(m, roots, groups, order), visible_last(m, roots, groups),
    ensures order.len() > 0, length(order) > 0, parent(m, roots) == Some(order.last().0),
        m.contains_key(order.last().0),
        length(order) == begin(order, order.len() - 1) + m[order.last().0].len,
        begin(order, order.len() - 1) < length(order),
{
    entries(m, roots, groups, order);
    let i = order.len() - 1;
    let k = order[i].0;
    assert(k == keys(m, roots).last());
    assert(m.contains_key(k));
    assert(crate::run::valid(k, m[k]));
    extract(m, keys(m, roots), order, current(m, groups), i);
}

pub(crate) proof fn anchor(
    m: Runs, roots: Seq<ElementId>, groups: &Groups, order: Order,
    after: Option<ElementId>, deletes: Seq<ElementSpan>,
)
    requires forest(m, roots), cached(m, roots, groups, order), visible_last(m, roots, groups),
        after.is_some(), represents(order, length(order) - 1, after.unwrap()),
        valid(deletes), expand(deletes).len() == 0,
    ensures site(m, after, parent(m, roots)), deletes.len() == 0,
{
    if deletes.len() > 0 {
        assert(deletes[deletes.len() - 1].first.character <= deletes.last().last);
        assert(ids(deletes.last()).len() > 0);
    }
    nonempty(m, roots, groups, order);
    let id = after.unwrap();
    let pos = length(order) - 1;
    let i = choose|i: int| 0 <= i < order.len() && begin(order, i) <= pos < (#[trigger] order[i]).1
        && id.insertion == order[i].0.insertion
        && id.character == order[i].0.character + (pos - begin(order, i));
    let last = order.len() - 1;
    if i < last {
        assert(order[i].1 <= order[last - 1].1);
        assert(order[i].1 <= begin(order, last));
    }
    assert(i == last);
    assert(owner(m, order[last].0, id));
}
}
