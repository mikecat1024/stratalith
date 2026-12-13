use crate::TextReplica;
use crate::element::{ElementId, ElementSpan, expand, ids, valid};
use crate::reindex::current;
use crate::replica_lookup::{at, resolve, single};
use crate::replica_walk::{complete, keys};
use crate::scalar_index::{exact, visible};
use crate::undo_live::ready;
use crate::visible::{length, represents, slice};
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
