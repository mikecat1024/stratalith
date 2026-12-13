use crate::element::ElementId;
use vstd::prelude::*;

verus! {
pub(crate) proof fn narrowed(all: Seq<ElementId>, old_set: Set<ElementId>, new_set: Set<ElementId>)
    requires new_set.subset_of(old_set),
    ensures all.filter(|id: ElementId| new_set.contains(id))
        == all.filter(|id: ElementId| old_set.contains(id)).filter(|id: ElementId| new_set.contains(id)),
    decreases all.len(),
{
    reveal(Seq::filter);
    if all.len() > 0 {
        let old = |id: ElementId| old_set.contains(id);
        let new = |id: ElementId| new_set.contains(id);
        narrowed(all.drop_last(), old_set, new_set);
        assert(new(all.last()) ==> old(all.last()));
        all.drop_last().filter(old).lemma_filter_push(all.last(), new);
    }
}

pub(crate) proof fn uniform(xs: Seq<ElementId>, pred: spec_fn(ElementId) -> bool, keep: bool)
    requires forall|i: int| 0 <= i < xs.len() ==> pred(#[trigger] xs[i]) == keep,
    ensures xs.filter(pred) == if keep { xs } else { seq![] },
    decreases xs.len(),
{
    reveal(Seq::filter);
    if xs.len() > 0 {
        assert forall|i: int| 0 <= i < xs.drop_last().len() implies
            pred(#[trigger] xs.drop_last()[i]) == keep by {
            assert(xs.drop_last()[i] == xs[i]);
        }
        uniform(xs.drop_last(), pred, keep);
        assert(xs.drop_last().push(xs.last()) =~= xs);
    }
}

pub(crate) proof fn remove_range(
    xs: Seq<ElementId>, start: int, end: int, removed: Seq<ElementId>, prior: Set<ElementId>,
)
    requires
        0 <= start <= end <= xs.len(), xs.no_duplicates(), removed == xs.subrange(start, end),
        forall|i: int| 0 <= i < xs.len() ==> prior.contains(#[trigger] xs[i]),
    ensures xs.filter(|id: ElementId| prior.difference(removed.to_set()).contains(id))
        == xs.take(start) + xs.skip(end),
{
    let keep = |id: ElementId| prior.difference(removed.to_set()).contains(id);
    let left = xs.take(start);
    let right = xs.skip(end);
    removed.to_set_ensures();
    assert forall|i: int| 0 <= i < xs.len() && (i < start || end <= i) implies
        keep(#[trigger] xs[i]) by {
        if removed.contains(xs[i]) {
            let j = choose|j: int| 0 <= j < removed.len() && removed[j] == xs[i];
            assert(xs[start + j] == xs[i]);
        }
    }
    assert forall|i: int| 0 <= i < left.len() implies keep(#[trigger] left[i]) by {
        assert(left[i] == xs[i]);
    }
    assert forall|i: int| 0 <= i < right.len() implies keep(#[trigger] right[i]) by {
        assert(right[i] == xs[end + i]);
    }
    assert forall|i: int| 0 <= i < removed.len() implies !keep(#[trigger] removed[i]) by {
        assert(removed.to_set().contains(removed[i]));
    }
    uniform(left, keep, true);
    uniform(removed, keep, false);
    uniform(right, keep, true);
    assert(xs =~= left + removed + right);
    Seq::filter_distributes_over_add(left, removed, keep);
    Seq::filter_distributes_over_add(left + removed, right, keep);
    assert(left + seq![] =~= left);
}
}
