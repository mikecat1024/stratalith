use crate::attachment::forest;
use crate::element::{self, ElementId, OperationId, TextEdit};
use crate::reindex::{self, current};
use crate::replica_lookup::{at, resolve, unique};
use crate::replica_offsets::{Show, correct, count};
use crate::replica_walk::{complete, keys};
use crate::run::Run;
use crate::run_map::{Runs, layout};
use crate::undo::UndoneGroups;
use crate::visible;
use std::collections::BTreeMap;
use std::ops::Range;
use vstd::{prelude::*, std_specs::btree::btree_map_wf};

verus! {
proof fn selection(
    m: Runs, all: Seq<ElementId>, show: Show, order: Seq<(ElementId, usize)>,
    start: int, end: int, anchor: Option<ElementId>, ids: Seq<ElementId>,
)
    requires
        layout(m), all.to_set() == m.dom(), all.no_duplicates(),
        correct(m, all, show, order), order.len() == all.len(),
        visible::slice(order, start, end, ids),
        anchor.is_some() ==> visible::represents(order, start - 1, anchor.unwrap()),
    ensures
        forall|i: int| 0 <= i < ids.len() ==> at(m, all, show, start + i, #[trigger] ids[i]),
        ids.no_duplicates(),
        anchor.is_some() ==> at(m, all, show, start - 1, anchor.unwrap()) && !ids.contains(anchor.unwrap()),
{
    assert forall|i: int| 0 <= i < ids.len() implies at(m, all, show, start + i, #[trigger] ids[i]) by {
        resolve(m, all, show, order, start + i, ids[i]);
    }
    assert forall|i: int, j: int| 0 <= i < ids.len() && 0 <= j < ids.len() && i != j
        implies #[trigger] ids[i] != #[trigger] ids[j] by {
        if ids[i] == ids[j] {
            unique(m, all, show, start + i, start + j, ids[i]);
        }
    }
    if let Some(id) = anchor {
        resolve(m, all, show, order, start - 1, id);
        if ids.contains(id) {
            let i = choose|i: int| 0 <= i < ids.len() && ids[i] == id;
            unique(m, all, show, start - 1, start + i, id);
        }
    }
}

pub(crate) fn query(
    runs: &BTreeMap<ElementId, Run>, roots: &[ElementId],
    groups: &UndoneGroups<OperationId, (u64, OperationId)>,
    offset: usize, range: Range<usize>, text: String,
) -> (out: (Option<ElementId>, Option<TextEdit>))
    requires
        btree_map_wf(runs), forest(runs@, roots@), groups.well_formed(),
        reindex::representable(runs@, roots@, groups),
    ensures ({
        let all = keys(runs@, roots@);
        let show = current(runs@, groups);
        let len = count(runs@, all, show, all.len() as int);
        &&& out.0.is_some() == (offset < len)
        &&& out.0.is_some() ==> at(runs@, all, show, offset as int, out.0.unwrap())
        &&& out.1.is_some() == (range.start <= range.end <= len)
        &&& out.1.is_some() ==> match out.1.unwrap() {
            TextEdit::Replace { insert_after, deletes, text: inserted } => {
                let ids = element::expand(deletes@);
                &&& inserted == text
                &&& insert_after.is_some() == (range.start > 0)
                &&& insert_after.is_some() ==> at(runs@, all, show, range.start - 1, insert_after.unwrap())
                    && !ids.contains(insert_after.unwrap())
                &&& element::valid(deletes@)
                &&& ids.len() == range.end - range.start
                &&& ids.no_duplicates()
                &&& forall|i: int| 0 <= i < ids.len() ==>
                    at(runs@, all, show, range.start + i, #[trigger] ids[i])
            },
            _ => false,
        }
    }),
{
    let mut order = Vec::new();
    reindex::head(runs, roots, &mut order, groups);
    let point = visible::visible_at(&order, offset);
    let edit = visible::head_replace(&order, range, text);
    proof {
        let all = keys(runs@, roots@);
        let show = current(runs@, groups);
        if let Some(id) = point {
            resolve(runs@, all, show, order@, offset as int, id);
        }
        if let Some(TextEdit::Replace { insert_after, deletes, .. }) = &edit {
            selection(runs@, all, show, order@, range.start as int, range.end as int,
                *insert_after, element::expand(deletes@));
        }
    }
    (point, edit)
}
}

use crate::range_lookup::{exact, find, result};
use crate::registration::covered;
use crate::run_map::owner;
use crate::tail_index::cached;
use crate::tail_record::Order;
use crate::undo_update::Groups;

verus! {
pub(crate) open spec fn interval(
    m: Runs, all: Seq<ElementId>, show: Show, id: ElementId, result: Range<usize>,
) -> bool {
    exists|i: int| 0 <= i < all.len() && #[trigger] owner(m, all[i], id) && {
        let start = count(m, all, show, i);
        if show(all[i]) {
            result.start == start + id.character - all[i].character && result.end == result.start + 1
        } else {
            result.start == start && result.end == result.start
        }
    }
}

// A hidden scalar still belongs to a run. Its empty range is at the
// number of visible scalars preceding that run in traversal order.
pub(crate) proof fn from_rows(
    m: Runs, roots: Seq<ElementId>, groups: &Groups, order: Order,
    id: ElementId, r: Option<Range<usize>>,
)
    requires forest(m, roots), cached(m, roots, groups, order), result(m, order, id, r),
    ensures
        r.is_some() == covered(m, id),
        r.is_some() ==> {
            let all = keys(m, roots);
            let show = current(m, groups);
            let span = r.unwrap();
            &&& interval(m, all, show, id, span)
            &&& span.start <= span.end <= visible::length(order)
            &&& span.start < span.end ==> at(m, all, show, span.start as int, id)
        },
{
    complete(m, roots);
    let all = keys(m, roots);
    let show = current(m, groups);
    if let Some(span) = r {
        let i = choose|i: int| 0 <= i < order.len() && owner(m, (#[trigger] order[i]).0, id);
        let key = order[i].0;
        assert(owner(m, key, id));
        assert(covered(m, id));
        assert(owner(m, all[i], id));
        assert(exact(order, i, id, r));
        crate::tail_rows::extract(m, all, order, show, i);
        assert(crate::run::valid(key, m[key]));
        if i > 0 { assert(order[i-1].1 == count(m, all, show, i)); }
        assert(visible::begin(order, i) == count(m, all, show, i));
        assert(show(key) == (span.start < span.end));
        assert(interval(m, all, show, id, span));
        assert(span.end <= order[i].1);
        assert(order[i].1 <= order.last().1);
        if span.start < span.end { assert(at(m, all, show, span.start as int, id)); }
    } else if covered(m, id) {
        let k = choose|k: ElementId| #[trigger] owner(m, k, id);
        assert(all.to_set().contains(k));
        assert(all.contains(k));
        let i = all.index_of(k);
        assert(all[i] == k && order[i].0 == k);
        assert(exact(order, i, id, r));
        assert(false);
    }
}

fn inverse(
    runs: &BTreeMap<ElementId, Run>, roots: &[ElementId], groups: &Groups, id: ElementId,
) -> (out: Option<Range<usize>>)
    requires btree_map_wf(runs), forest(runs@, roots@), groups.well_formed(),
        reindex::representable(runs@, roots@, groups),
    ensures out.is_some() == covered(runs@, id),
        out.is_some() ==> interval(runs@, keys(runs@, roots@), current(runs@, groups), id, out.unwrap()),
{
    let mut order = Vec::new();
    reindex::head(runs, roots, &mut order, groups);
    proof { crate::anchor_visible::valid(runs@, roots@, groups, order@); }
    let found = find(runs, &order, id);
    proof { from_rows(runs@, roots@, groups, order@, id, found); }
    let range = found?;
    if range.start < range.end {
        let point = visible::visible_at(&order, range.start).unwrap();
        proof {
            let all = keys(runs@, roots@);
            let show = current(runs@, groups);
            resolve(runs@, all, show, order@, range.start as int, point);
            crate::replica_lookup::single(runs@, all, show, range.start as int, point, id);
            assert(point == id);
        }
    }
    Some(range)
}
}
