use crate::attachment::forest;
use crate::range_lookup::{exact, find, valid_rows};
use crate::element::ElementId;
use crate::reindex::current;
use crate::replica_walk::{complete, keys};
use crate::run::Run;
use crate::run_map::{Runs, layout, owner};
use crate::tail_index::{cached, entries};
use crate::tail_record::Order;
use crate::undo_update::Groups;
use crate::visible::{self, begin, indexed, length, represents};
use std::collections::BTreeMap;
use std::ops::Range;
use vstd::{prelude::*, std_specs::btree::btree_map_wf};

verus! {
pub(crate) open spec fn unique_keys(order: Order) -> bool {
    forall|i: int, j: int| 0 <= i < order.len() && 0 <= j < order.len() &&
        (#[trigger] order[i]).0 == (#[trigger] order[j]).0 ==> i == j
}

pub(crate) proof fn valid(m: Runs, roots: Seq<ElementId>, groups: &Groups, order: Order)
    requires forest(m, roots), cached(m, roots, groups, order),
    ensures indexed(order), unique_keys(order), valid_rows(m, order),
{
    complete(m, roots);
    entries(m, roots, groups, order);
    let all = keys(m, roots);
    assert forall|i: int| 0 <= i < order.len() implies {
        let (k, end) = #[trigger] order[i];
        m.contains_key(k) && (end == begin(order, i) || end - begin(order, i) == m[k].len)
    } by {
        crate::tail_rows::extract(m, all, order, current(m, groups), i);
    }
    assert forall|i: int, j: int| 0 <= i < order.len() && 0 <= j < order.len() &&
        (#[trigger] order[i]).0 == (#[trigger] order[j]).0 implies i == j by {
        assert(all[i] == all[j]);
    }
}

// The ID itself selects the nonempty run, even beside hidden runs that
// share its start or end. No predecessor or row number is supplied.
pub(crate) fn by_id(
    runs: &BTreeMap<ElementId, Run>, order: &[(ElementId, usize)], id: ElementId, index: Ghost<usize>,
) -> (r: Range<usize>)
    requires btree_map_wf(runs), layout(runs@), indexed(order@), unique_keys(order@),
        valid_rows(runs@, order@), represents(order@, index@ as int, id),
    ensures r.start == index@, r.end == index@ + 1,
{
    let found = find(runs, order, id);
    proof {
        let pos = index@ as int;
        let i = choose|i: int| 0 <= i < order.len() && begin(order@, i) <= pos < (#[trigger] order@[i]).1
            && id.insertion == order@[i].0.insertion
            && id.character == order@[i].0.character + (pos - begin(order@, i));
        let k = order@[i].0;
        assert(order@[i].1 - begin(order@, i) == runs@[k].len);
        assert(owner(runs@, k, id));
        assert(exact(order@, i, id, found));
    }
    found.unwrap()
}

pub(crate) fn roundtrip(
    runs: &BTreeMap<ElementId, Run>, order: &[(ElementId, usize)], index: usize,
) -> (r: (ElementId, Range<usize>))
    requires btree_map_wf(runs), layout(runs@), indexed(order@), unique_keys(order@),
        valid_rows(runs@, order@), index < length(order@),
    ensures represents(order@, index as int, r.0), r.1.start == index, r.1.end == index + 1,
{
    let id = visible::visible_at(order, index).unwrap();
    (id, by_id(runs, order, id, Ghost(index)))
}
}
