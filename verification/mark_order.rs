use crate::attachment::forest;
use crate::element::{ElementId, OperationId};
use crate::mark_effect::effect;
use crate::reindex::current;
use crate::replica_lookup::{at, single};
use crate::replica_population::{length, population};
use crate::replica_walk::keys;
use crate::run_map::Runs;
use crate::scalar_filter::{narrowed, remove_range};
use crate::scalar_index::{exact, visible};
use crate::scalar_order::full;
use crate::scalar_text::{self, text};
use crate::undo::UndoneGroups;
use vstd::prelude::*;

verus! {
type Groups = UndoneGroups<OperationId, (u64, OperationId)>;
type Ids = Seq<ElementId>;

pub(crate) open spec fn result(
    a: Runs, b: Runs, roots: Ids, groups: &Groups, op: OperationId, start: int, end: int,
) -> bool {
    let xs = visible(a, roots, groups);
    let prior = text(a, roots, groups);
    &&& visible(b, roots, groups) ==
        if groups.inactive(op) { xs } else { xs.take(start) + xs.skip(end) }
    &&& text(b, roots, groups) ==
        if groups.inactive(op) { prior } else { prior.take(start) + prior.skip(end) }
}

proof fn selected(a: Runs, roots: Ids, groups: &Groups, start: int, end: int, ids: Ids)
    requires forest(a, roots), 0 <= start <= end <= length(a, roots, groups), ids.len() == end - start,
        forall|i: int| 0 <= i < ids.len() ==> at(a, keys(a, roots), current(a, groups), start+i, #[trigger] ids[i]),
    ensures ids == visible(a, roots, groups).subrange(start, end),
{
    exact(a, roots, groups);
    let xs = visible(a, roots, groups);
    assert forall|i: int| 0 <= i < ids.len() implies #[trigger] ids[i] == xs.subrange(start, end)[i] by {
        single(a, keys(a, roots), current(a, groups), start+i, ids[i], xs[start+i]);
    }
    assert(ids =~= xs.subrange(start, end));
}

pub(crate) proof fn deletion(
    a: Runs, b: Runs, roots: Ids, groups: &Groups, op: OperationId, start: int, end: int, ids: Ids,
)
    requires forest(a, roots), forest(b, roots), effect(a, b, ids, op), full(a, roots) == full(b, roots),
        0 <= start <= end <= length(a, roots, groups), ids.len() == end - start,
        forall|i: int| 0 <= i < ids.len() ==> at(a, keys(a, roots), current(a, groups), start+i, #[trigger] ids[i]),
        population(b, groups) == if groups.inactive(op) { population(a, groups) }
            else { population(a, groups).difference(ids.to_set()) },
    ensures result(a, b, roots, groups, op, start, end),
{
    let xs = visible(a, roots, groups);
    let old_set = population(a, groups);
    let new_set = population(b, groups);
    exact(a, roots, groups);
    selected(a, roots, groups, start, end, ids);
    if !groups.inactive(op) {
        assert(new_set.subset_of(old_set));
        narrowed(full(a, roots), old_set, new_set);
        remove_range(xs, start, end, ids, old_set);
        assert(visible(b, roots, groups) == xs.take(start) + xs.skip(end));
    }
    scalar_text::deletion(a, b, roots, groups, ids, op, start, end);
}
}
