use crate::attachment::forest;
use crate::element::{ElementId, OperationId};
use crate::reindex::current;
use crate::replica_lookup::{at, unique};
use crate::replica_offsets::{Show, count};
use crate::replica_population::{length, population, size};
use crate::replica_walk::{complete, keys};
use crate::run_map::{Runs, layout, owner, unique_owner};
use crate::scalar_order::{chunk, flatten, full};
use crate::undo::UndoneGroups;
use vstd::prelude::*;

verus! {
type Groups = UndoneGroups<OperationId, (u64, OperationId)>;
type Ids = Seq<ElementId>;

pub(crate) open spec fn visible(m: Runs, roots: Ids, groups: &Groups) -> Ids {
    full(m, roots).filter(|id: ElementId| population(m, groups).contains(id))
}

spec fn matches(m: Runs, show: Show, set: Set<ElementId>) -> bool {
    forall|k: ElementId, id: ElementId| #[trigger] owner(m, k, id) ==> show(k) == set.contains(id)
}

proof fn one(m: Runs, k: ElementId, show: Show, set: Set<ElementId>)
    requires layout(m), m.contains_key(k), matches(m, show, set),
    ensures ({
        let xs = chunk(k, m[k].len);
        &&& xs.filter(|id: ElementId| set.contains(id)) == if show(k) { xs } else { seq![] }
        &&& forall|i: int| 0 <= i < xs.len() ==>
            owner(m, k, #[trigger] xs[i]) && xs[i].character == k.character + i
    }),
{
    let xs = chunk(k, m[k].len);
    assert(crate::run::valid(k, m[k]));
    assert forall|i: int| 0 <= i < xs.len() implies
        owner(m, k, #[trigger] xs[i]) && xs[i].character == k.character + i by {
        assert(k.character + i <= u32::MAX);
    }
    assert forall|i: int| 0 <= i < xs.len() implies set.contains(#[trigger] xs[i]) == show(k) by {
        assert(owner(m, k, xs[i]));
    }
    crate::scalar_filter::uniform(xs, |id: ElementId| set.contains(id), show(k));
}

proof fn prefix(m: Runs, all: Ids, show: Show, set: Set<ElementId>, n: int)
    requires layout(m), all.to_set() == m.dom(), matches(m, show, set), 0 <= n <= all.len(),
    ensures ({
        let xs = flatten(m, all.take(n)).filter(|id: ElementId| set.contains(id));
        &&& xs.len() == count(m, all, show, n)
        &&& forall|pos: int| 0 <= pos < xs.len() ==> at(m, all, show, pos, #[trigger] xs[pos])
    }),
    decreases n,
{
    let pred = |id: ElementId| set.contains(id);
    if n == 0 {
        reveal(Seq::filter);
        assert(all.take(n) =~= seq![]);
        return;
    }
    prefix(m, all, show, set, n-1);
    let k = all[n-1];
    assert(all.to_set().contains(k));
    one(m, k, show, set);
    let prior = flatten(m, all.take(n-1));
    let part = chunk(k, m[k].len);
    assert(all.take(n).last() == k);
    assert(all.take(n).drop_last() =~= all.take(n-1));
    assert(flatten(m, all.take(n)) == prior + part);
    Seq::filter_distributes_over_add(prior, part, pred);
    let xs = flatten(m, all.take(n)).filter(pred);
    let start = prior.filter(pred).len() as int;
    assert(xs.len() == count(m, all, show, n));
    assert forall|pos: int| 0 <= pos < xs.len() implies at(m, all, show, pos, #[trigger] xs[pos]) by {
        if pos < start {
            assert(xs[pos] == prior.filter(pred)[pos]);
        } else {
            assert(show(k));
            assert(xs[pos] == part[pos-start]);
            assert(owner(m, all[n-1], xs[pos]));
            assert(pos == count(m, all, show, n-1) + xs[pos].character - k.character);
        }
    }
}

pub(crate) proof fn exact(m: Runs, roots: Ids, groups: &Groups)
    requires forest(m, roots),
    ensures ({
        let xs = visible(m, roots, groups);
        &&& xs.len() == length(m, roots, groups) && xs.no_duplicates()
        &&& forall|pos: int| 0 <= pos < xs.len() ==> {
            &&& at(m, keys(m, roots), current(m, groups), pos, #[trigger] xs[pos])
            &&& population(m, groups).contains(xs[pos])
        }
    }),
{
    let all = keys(m, roots);
    let set = population(m, groups);
    let show = current(m, groups);
    complete(m, roots);
    size(m, roots, groups);
    assert forall|k: ElementId, id: ElementId| #[trigger] owner(m, k, id) implies show(k) == set.contains(id) by {
        if set.contains(id) {
            let p = choose|p: ElementId| #[trigger] owner(m, p, id) && show(p);
            unique_owner(m, k, id);
            assert(k == p);
        }
    }
    prefix(m, all, show, set, all.len() as int);
    assert(all.take(all.len() as int) =~= all);
    let xs = visible(m, roots, groups);
    assert forall|i: int, j: int| 0 <= i < j < xs.len() implies
        #[trigger] xs[i] != #[trigger] xs[j] by {
        if xs[i] == xs[j] { unique(m, all, show, i, j, xs[i]); }
    }
    assert forall|i: int| 0 <= i < xs.len() implies set.contains(#[trigger] xs[i]) by {
        full(m, roots).lemma_filter_pred(|id: ElementId| set.contains(id), i);
    }
}
}
