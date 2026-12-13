use super::{element::ElementId, run::{self, Run}};
use std::collections::BTreeMap;
use std::ops::Range;
#[cfg(verus_keep_ghost)]
use crate::{
    anchor_visible::unique_keys,
    run_map::{Runs, apart, layout, owner, unique_owner},
    tail_record::Order,
    visible::{begin, indexed},
};
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, std_specs::btree::btree_map_wf};

#[cfg(verus_keep_ghost)]
verus! {
pub(super) open spec fn valid_rows(m: Runs, order: Order) -> bool {
    forall|i: int| 0 <= i < order.len() ==> {
        let (key, end) = #[trigger] order[i];
        m.contains_key(key) && (end == begin(order, i) || end - begin(order, i) == m[key].len)
    }
}

pub(super) open spec fn exact(
    order: Order, i: int, id: ElementId, r: Option<Range<usize>>,
) -> bool {
    let start = begin(order, i);
    let span = r.unwrap();
    &&& r.is_some()
    &&& if order[i].1 == start {
        span.start == start && span.end == start
    } else {
        span.start == start + id.character - order[i].0.character && span.end == span.start + 1
    }
}

pub(super) open spec fn result(
    m: Runs, order: Order, id: ElementId, r: Option<Range<usize>>,
) -> bool {
    &&& forall|i: int| 0 <= i < order.len() && owner(m, (#[trigger] order[i]).0, id)
        ==> exact(order, i, id, r)
    &&& r.is_some() ==> exists|i: int| 0 <= i < order.len() && owner(m, (#[trigger] order[i]).0, id)
}

proof fn hit(m: Runs, order: Order, id: ElementId, i: int, r: Option<Range<usize>>)
    requires layout(m), unique_keys(order), 0 <= i < order.len(),
        owner(m, order[i].0, id), exact(order, i, id, r),
    ensures result(m, order, id, r),
{
    unique_owner(m, order[i].0, id);
    assert forall|j: int| 0 <= j < order.len() && owner(m, (#[trigger] order[j]).0, id)
        implies exact(order, j, id, r) by {
        assert(order[j].0 == order[i].0);
        assert(j == i);
    }
}

type Row = (ElementId, usize);

spec fn eligible(key: ElementId, id: ElementId) -> bool {
    key.insertion == id.insertion && key.character <= id.character
}

spec fn scanned(m: Runs, order: Order, id: ElementId, n: int, best: Option<Row>) -> bool {
    &&& best.is_some() ==> {
        let row = best.unwrap();
        eligible(row.0, id) && exists|i: int| 0 <= i < n && (#[trigger] order[i]) == row
            && begin(order, i) == row.1
    }
    &&& forall|i: int| 0 <= i < n ==> {
        let (key, end) = #[trigger] order[i];
        if end == begin(order, i) {
            eligible(key, id) ==> best.is_some() && key.character <= best.unwrap().0.character
        } else {
            !owner(m, key, id)
        }
    }
}

proof fn advance(
    m: Runs, order: Order, id: ElementId, n: int, prior: Option<Row>, next: Option<Row>,
)
    requires 0 <= n < order.len(), scanned(m, order, id, n, prior),
        order[n].1 != begin(order, n) ==> !owner(m, order[n].0, id),
        next == if order[n].1 == begin(order, n) && eligible(order[n].0, id)
            && (prior.is_none() || prior.unwrap().0.character < order[n].0.character)
            { Some(order[n]) } else { prior },
    ensures scanned(m, order, id, n + 1, next),
{
    if next.is_some() {
        let row = next.unwrap();
        if next == prior {
            let i = choose|i: int| 0 <= i < n && (#[trigger] order[i]) == row
                && begin(order, i) == row.1;
            assert(i < n + 1);
        } else {
            assert(order[n] == row && begin(order, n) == row.1);
        }
        assert(exists|i: int| 0 <= i < n + 1 && (#[trigger] order[i]) == row
            && begin(order, i) == row.1);
    }
    assert forall|i: int| 0 <= i < n + 1 implies {
        let (key, end) = #[trigger] order[i];
        if end == begin(order, i) {
            eligible(key, id) ==> next.is_some() && key.character <= next.unwrap().0.character
        } else {
            !owner(m, key, id)
        }
    } by {
        if i < n && prior.is_some() {
            assert(next.is_some() && prior.unwrap().0.character <= next.unwrap().0.character);
        }
    }
}

proof fn candidate(
    m: Runs, order: Order, id: ElementId, row: Row,
) -> (i: int)
    requires valid_rows(m, order), scanned(m, order, id, order.len() as int, Some(row)),
    ensures 0 <= i < order.len(), order[i] == row, begin(order, i) == row.1,
        m.contains_key(row.0),
{
    choose|i: int| 0 <= i < order.len() && (#[trigger] order[i]) == row && begin(order, i) == row.1
}

// Disjoint runs cannot start inside one another. If a hidden run owns id,
// no later start from that insertion can still be at or before id.
proof fn miss(m: Runs, order: Order, id: ElementId, best: Option<Row>)
    requires layout(m), valid_rows(m, order), scanned(m, order, id, order.len() as int, best),
        best.is_some() ==> !owner(m, best.unwrap().0, id),
    ensures result(m, order, id, None),
{
    assert forall|i: int| 0 <= i < order.len() implies !owner(m, (#[trigger] order[i]).0, id) by {
        let key = order[i].0;
        if owner(m, key, id) {
            assert(order[i].1 == begin(order, i));
            assert(eligible(key, id));
            assert(best.is_some());
            candidate(m, order, id, best.unwrap());
            let other = best.unwrap().0;
            assert(key.character <= other.character <= id.character);
            assert(key != other);
            assert(apart(key, m[key].len, other, m[other].len));
            assert(run::valid(other, m[other]));
        }
    }
}
}

// Visible widths give the run length directly. Try the first hidden
// candidate immediately. If it misses, defer any further lookup until
// the closest possible start is known, even for a heavily split run.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires btree_map_wf(runs), layout(runs@), indexed(order@), unique_keys(order@),
        valid_rows(runs@, order@),
    ensures result(runs@, order@, id, r),
))]
pub(super) fn find(
    runs: &BTreeMap<ElementId, Run>,
    order: &[(ElementId, usize)],
    id: ElementId,
) -> Option<Range<usize>> {
    let mut best: Option<(ElementId, usize)> = None;
    let mut start = 0;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            btree_map_wf(runs), layout(runs@), indexed(order@), unique_keys(order@),
            valid_rows(runs@, order@), i <= order.len(), start == begin(order@, i as int),
            scanned(runs@, order@, id, i as int, best),
        decreases order.len() - i,
    ))]
    while i < order.len() {
        let (key, end) = order[i];
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost prior = best; }
        // The sequence usually rejects unrelated runs before the writer comparison.
        if key.insertion.sequence == id.insertion.sequence
            && key.insertion == id.insertion
            && key.character <= id.character
        {
            if end != start {
                let delta = (id.character - key.character) as usize;
                if delta < end - start {
                    let pos = start + delta;
                    let span = Some(pos..pos + 1);
                    #[cfg(verus_keep_ghost)]
                    proof! { hit(runs@, order@, id, i as int, span); }
                    return span;
                }
            } else {
                let closer = match best {
                    None => {
                        if run::contains(key, run::get(runs, key).len, id) {
                            let span = Some(start..start);
                            #[cfg(verus_keep_ghost)]
                            proof! { hit(runs@, order@, id, i as int, span); }
                            return span;
                        }
                        true
                    }
                    Some((old, _)) => old.character < key.character,
                };
                if closer {
                    best = Some((key, start));
                }
            }
        }
        #[cfg(verus_keep_ghost)]
        proof! { advance(runs@, order@, id, i as int, prior, best); }
        start = end;
        i += 1;
    }
    if let Some((key, pos)) = best {
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost j = candidate(runs@, order@, id, (key, pos)); }
        let len = run::get(runs, key).len;
        if run::contains(key, len, id) {
            let span = Some(pos..pos);
            #[cfg(verus_keep_ghost)]
            proof! { hit(runs@, order@, id, j, span); }
            return span;
        }
    }
    #[cfg(verus_keep_ghost)]
    proof! { miss(runs@, order@, id, best); }
    None
}
