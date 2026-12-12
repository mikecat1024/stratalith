use crate::attachment::{candidate, forest, locate};
use crate::element::ElementId;
use crate::reindex::current;
use crate::replica_walk::{complete, keys};
use crate::run::{Run, containing};
use crate::run_map::{Runs, owner, unique_owner};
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
    ensures indexed(order), unique_keys(order),
{
    complete(m, roots);
    let all = keys(m, roots);
    assert forall|i: int, j: int| 0 <= i < order.len() && 0 <= j < order.len() &&
        (#[trigger] order[i]).0 == (#[trigger] order[j]).0 implies i == j by {
        assert(all[i] == all[j]);
    }
}

spec fn row(order: Order, index: int, id: ElementId, i: int) -> bool {
    &&& 0 <= i < order.len()
    &&& begin(order, i) <= index < order[i].1
    &&& id.insertion == order[i].0.insertion
    &&& id.character == order[i].0.character + index - begin(order, i)
}

proof fn witness(order: Order, index: int, id: ElementId) -> (i: int)
    requires represents(order, index, id),
    ensures row(order, index, id, i),
{
    choose|i: int| 0 <= i < order.len() && begin(order, i) <= index < (#[trigger] order[i]).1
        && id.insertion == order[i].0.insertion
        && id.character == order[i].0.character + (index - begin(order, i))
}

// A nonempty row is selected even when adjacent hidden runs repeat an end.
fn span(order: &[(ElementId, usize)], index: usize, id: ElementId, key: ElementId, i: Ghost<int>)
    -> (r: Range<usize>)
    requires indexed(order@), unique_keys(order@), row(order@, index as int, id, i@),
        order@[i@].0 == key,
    ensures r.start == index, r.end == index + 1,
{
    proof {
        assert forall|j: int| 0 <= j < order.len() && (#[trigger] order@[j]).0 == key
            && order@[j].1 != begin(order@, j)
            implies id.character - key.character < order@[j].1 - begin(order@, j) by {
            assert(j == i@);
        }
    }
    let range = visible::range_of(order, key, id);
    proof {
        let j = choose|j: int| 0 <= j < order.len() && (#[trigger] order@[j]).0 == key && {
            let start = begin(order@, j);
            if order@[j].1 == start { range.start == start && range.end == start }
            else { range.start == start + id.character - key.character && range.end == range.start + 1 }
        };
        assert(j == i@);
    }
    range
}

pub(crate) fn roundtrip(order: &[(ElementId, usize)], index: usize) -> (r: (ElementId, Range<usize>))
    requires indexed(order@), unique_keys(order@), index < length(order@),
    ensures represents(order@, index as int, r.0), r.1.start == index, r.1.end == index + 1,
{
    let id = visible::visible_at(order, index).unwrap();
    let (i, _) = visible::locate(order, index).unwrap();
    proof {
        let j = witness(order@, index as int, id);
        assert(order@[j].1 > index);
        if j > 0 { assert(order@[j-1].1 <= index); }
        assert(j == i);
    }
    (id, span(order, index, id, order[i].0, Ghost(i as int)))
}

// UnionString recovers the run from the ID alone. A valid predecessor
// must identify the very same row as the forward visible lookup.
pub(crate) fn by_id<F: Fn(&BTreeMap<ElementId, Run>, ElementId) -> Option<(ElementId, usize)>>(
    runs: &BTreeMap<ElementId, Run>, roots: &[ElementId], groups: &Groups,
    order: &[(ElementId, usize)], index: usize, read: F,
) -> (r: (ElementId, Range<usize>))
    requires btree_map_wf(runs), forest(runs@, roots@), cached(runs@, roots@, groups, order@),
        crate::mark_bounds::search(read), index < length(order@),
    ensures represents(order@, index as int, r.0), r.1.start == index, r.1.end == index + 1,
{
    let id = visible::visible_at(order, index).unwrap();
    let entry = read(runs, id);
    let found = containing(entry, id);
    let ghost i = witness(order@, index as int, id);
    proof {
        let m = runs@;
        valid(m, roots@, groups, order@);
        entries(m, roots@, groups, order@);
        let k = order@[i].0;
        crate::tail_rows::extract(m, keys(m, roots@), order@, current(m, groups), i);
        assert(current(m, groups)(k));
        assert(owner(m, k, id));
        unique_owner(m, k, id);
        assert(read.requires((runs, id)));
        assert(read.ensures((runs, id), entry));
        assert(candidate(m, id, entry));
        locate(m, id, entry);
        assert(entry.unwrap().0 == k);
        assert(found == Some(k));
    }
    (id, span(order, index, id, found.unwrap(), Ghost(i)))
}
}
