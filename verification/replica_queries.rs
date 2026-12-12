use crate::attachment::forest;
use crate::element::{self, ElementId, OperationId, TextEdit};
use crate::reindex::{self, current};
use crate::replica_lookup::{at, resolve, unique};
use crate::replica_offsets::{Show, correct, count};
use crate::replica_walk::keys;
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

use crate::attachment::{candidate, locate};
use crate::registration::covered;
use crate::run_map::owner;

verus! {
spec fn interval(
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

// Reuse the same predecessor assumption as insertion. Hidden IDs retain
// their position in the traversal even when the visible text is empty.
fn inverse(
    runs: &BTreeMap<ElementId, Run>, roots: &[ElementId],
    groups: &UndoneGroups<OperationId, (u64, OperationId)>,
    id: ElementId, entry: Option<(ElementId, usize)>,
) -> (out: Option<Range<usize>>)
    requires btree_map_wf(runs), forest(runs@, roots@), groups.well_formed(),
        reindex::representable(runs@, roots@, groups), candidate(runs@, id, entry),
    ensures out.is_some() == covered(runs@, id),
        out.is_some() ==> interval(runs@, keys(runs@, roots@), current(runs@, groups), id, out.unwrap()),
{
    let mut order = Vec::new();
    reindex::head(runs, roots, &mut order, groups);
    let found = crate::run::containing(entry, id);
    let ghost m = runs@;
    let ghost all = keys(m, roots@);
    let ghost show = current(m, groups);
    proof {
        if covered(m, id) { locate(m, id, entry); }
        if let Some(k) = found { assert(owner(m, k, id)); }
    }
    let key = found?;
    proof {
        assert(owner(m, key, id));
        assert(all.to_set().contains(key));
        let j = all.index_of(key);
        assert(order@[j].0 == key);
        assert forall|i: int| 0 <= i < order.len() && (#[trigger] order@[i]).0 == key
            && order@[i].1 != visible::begin(order@, i)
            implies id.character - key.character < order@[i].1 - visible::begin(order@, i) by {
            if i > 0 { assert(order@[i-1].1 == count(m, all, show, i)); }
            assert(visible::begin(order@, i) == count(m, all, show, i));
            assert(show(key));
        }
    }
    let range = visible::range_of(&order, key, id);
    proof {
        let i = choose|i: int| 0 <= i < order.len() && (#[trigger] order@[i]).0 == key && {
            let start = visible::begin(order@, i);
            if order@[i].1 == start { range.start == start && range.end == start }
            else { range.start == start + id.character - key.character && range.end == range.start + 1 }
        };
        assert(owner(m, all[i], id));
        assert(crate::run::valid(key, m[key]));
        if i > 0 { assert(order@[i-1].1 == count(m, all, show, i)); }
        assert(visible::begin(order@, i) == count(m, all, show, i));
        assert(show(key) == (range.start < range.end));
        assert(interval(m, all, show, id, range));
        if range.start < range.end {
            assert(at(m, all, show, range.start as int, id));
            assert(range.end <= order@[i].1);
            assert(order@[i].1 <= order@.last().1);
        }
    }
    if range.start < range.end {
        let point = visible::visible_at(&order, range.start).unwrap();
        proof {
            resolve(m, all, show, order@, range.start as int, point);
            crate::replica_lookup::single(m, all, show, range.start as int, point, id);
            assert(point == id);
        }
    }
    Some(range)
}
}
