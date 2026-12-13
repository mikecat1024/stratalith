use crate::TextReplica;
use crate::element::{ElementId, ElementSpan, expand, ids, valid};
use crate::range_lookup::result;
use crate::registration::covered;
use crate::reindex::current;
use crate::replica_lookup::{at, resolve, single};
use crate::replica_offsets::count;
use crate::replica_queries::from_rows;
use crate::replica_walk::{complete, keys};
use crate::run_map::{owner, unique_owner};
use crate::scalar_index::{exact, visible};
use crate::undo_live::ready;
use crate::visible::{length, represents, slice};
use std::ops::Range;
use vstd::prelude::*;

verus! {
// The cached offsets select the same scalars as walking the insertion tree
// and filtering out hidden elements, including runs with zero visible width.
pub(crate) proof fn lookup(replica: &TextReplica, pos: int, id: ElementId)
    requires
        ready(&replica.history, &replica.state),
        0 <= pos < length(replica.state.union.order@),
        represents(replica.state.union.order@, pos, id),
    ensures ({
        let u = &replica.state.union;
        id == visible(u.runs@, u.roots@, &replica.state.undone_groups)[pos]
    }),
{
    let u = &replica.state.union;
    let m = u.runs@;
    let groups = &replica.state.undone_groups;
    let all = keys(m, u.roots@);
    let show = current(m, groups);
    let xs = visible(m, u.roots@, groups);
    complete(m, u.roots@);
    exact(m, u.roots@, groups);
    assert(xs.len() == length(u.order@));
    resolve(m, all, show, u.order@, pos, id);
    assert(at(m, all, show, pos, xs[pos]));
    single(m, all, show, pos, id, xs[pos]);
}

// Hidden scalars in a run all sit immediately after the visible scalars
// preceding that run in the insertion tree.
pub(crate) open spec fn hidden_at(replica: &TextReplica, id: ElementId, offset: usize) -> bool {
    let u = &replica.state.union;
    let m = u.runs@;
    let all = keys(m, u.roots@);
    let show = current(m, &replica.state.undone_groups);
    exists|i: int| 0 <= i < all.len() && #[trigger] owner(m, all[i], id)
        && !show(all[i]) && offset == count(m, all, show, i)
}

pub(crate) proof fn range(replica: &TextReplica, id: ElementId, r: Option<Range<usize>>)
    requires
        ready(&replica.history, &replica.state),
        result(replica.state.union.runs@, replica.state.union.order@, id, r),
    ensures ({
        let u = &replica.state.union;
        let xs = visible(u.runs@, u.roots@, &replica.state.undone_groups);
        &&& r.is_some() == covered(u.runs@, id)
        &&& forall|p: int| 0 <= p < xs.len() && #[trigger] xs[p] == id
            ==> r.is_some() && r.unwrap().start == p && r.unwrap().end == p + 1
        &&& r matches Some(span) ==> {
            &&& span.start <= span.end <= xs.len()
            &&& if xs.contains(id) {
                span.end == span.start + 1 && xs[span.start as int] == id
            } else {
                span.start == span.end && hidden_at(replica, id, span.start)
            }
        }
    }),
{
    let u = &replica.state.union;
    let m = u.runs@;
    let order = u.order@;
    let groups = &replica.state.undone_groups;
    let all = keys(m, u.roots@);
    let show = current(m, groups);
    let xs = visible(m, u.roots@, groups);
    from_rows(m, u.roots@, groups, order, id, r);
    exact(m, u.roots@, groups);
    assert(xs.len() == length(order));
    if xs.contains(id) {
        let p = xs.index_of(id);
        assert(xs[p] == id);
        assert(at(m, all, show, p, id));
        let i = choose|i: int| 0 <= i < all.len() && show(all[i]) && #[trigger] owner(m, all[i], id)
            && p == count(m, all, show, i) + id.character - all[i].character;
        unique_owner(m, all[i], id);
        assert(covered(m, id));
        assert forall|k: ElementId| #[trigger] owner(m, k, id) implies show(k) by {
            assert(k == all[i]);
        }
    }
    if let Some(span) = r {
        let i = choose|i: int| 0 <= i < all.len() && #[trigger] owner(m, all[i], id) && {
            let start = count(m, all, show, i);
            if show(all[i]) {
                span.start == start + id.character - all[i].character && span.end == span.start + 1
            } else {
                span.start == start && span.end == start
            }
        };
        if show(all[i]) {
            let p = span.start as int;
            assert(at(m, all, show, p, id));
            assert(at(m, all, show, p, xs[p]));
            single(m, all, show, p, id, xs[p]);
            assert(xs.contains(id));
        } else {
            assert(!xs.contains(id));
            assert(hidden_at(replica, id, span.start));
        }
    }
    assert forall|p: int| 0 <= p < xs.len() && #[trigger] xs[p] == id
        implies r.is_some() && r.unwrap().start == p && r.unwrap().end == p + 1 by {
        assert(xs.contains(id));
        assert(xs[r.unwrap().start as int] == id);
        assert(p == r.unwrap().start);
    }
}

pub(crate) proof fn spans(replica: &TextReplica, start: int, end: int, spans: Seq<ElementSpan>)
    requires
        ready(&replica.history, &replica.state),
        0 <= start <= end <= length(replica.state.union.order@),
        valid(spans), slice(replica.state.union.order@, start, end, expand(spans)),
    ensures ({
        let u = &replica.state.union;
        let xs = visible(u.runs@, u.roots@, &replica.state.undone_groups);
        &&& expand(spans) == xs.subrange(start, end)
        &&& (spans.len() == 0) == (start == end)
    }),
{
    let u = &replica.state.union;
    let groups = &replica.state.undone_groups;
    let xs = visible(u.runs@, u.roots@, groups);
    exact(u.runs@, u.roots@, groups);
    let deleted = expand(spans);
    assert forall|i: int| 0 <= i < deleted.len() implies #[trigger] deleted[i] == xs[start+i] by {
        lookup(replica, start+i, deleted[i]);
    }
    assert(deleted =~= xs.subrange(start, end));
    if spans.len() > 0 {
        assert(spans[spans.len()-1].first.character <= spans.last().last);
        assert(ids(spans.last()).len() > 0);
    }
}
}
