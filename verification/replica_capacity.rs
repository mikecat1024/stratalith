use crate::attachment::forest;
use crate::element::{ElementId, OperationId, TextOperation};
use crate::first_success::{first, inserted, selected};
use crate::registration::covered;
use crate::registration_history::Log;
use crate::reindex;
use crate::replica_lookup::{at, unique};
use crate::replica_offsets::{Show, count};
use crate::replica_walk;
use crate::run_map::{Runs, layout, owner};
use crate::undo::UndoneGroups;
use vstd::prelude::*;

verus! {
pub(crate) open spec fn bound(m: Runs, ids: Set<ElementId>) -> bool {
    &&& ids.len() <= usize::MAX
    &&& forall|id: ElementId| #[trigger] covered(m, id) ==> ids.contains(id)
}

pub(crate) open spec fn within_limit(m: Runs) -> bool {
    exists|ids: Set<ElementId>| #[trigger] bound(m, ids)
}

// Locate a visible position in the prefix before any narrowing to usize.
pub(crate) proof fn locate(m: Runs, keys: Seq<ElementId>, show: Show, n: int, pos: int)
    requires layout(m), keys.to_set() == m.dom(), 0 <= n <= keys.len(),
        0 <= pos < count(m, keys, show, n),
    ensures exists|id: ElementId| #[trigger] at(m, keys, show, pos, id) && covered(m, id),
    decreases n,
{
    assert(n > 0);
    let start = count(m, keys, show, n - 1);
    if pos < start {
        locate(m, keys, show, n - 1, pos);
    } else {
        let k = keys[n - 1];
        assert(keys.to_set().contains(k));
        assert(m.contains_key(k));
        assert(crate::run::valid(k, m[k]));
        assert(show(k) && pos - start < m[k].len);
        let id = ElementId { insertion: k.insertion, character: (k.character + pos - start) as u32 };
        assert(owner(m, k, id));
        assert(at(m, keys, show, pos, id));
    }
}

// Each visible position contributes a distinct ID to the covering set.
proof fn fits(m: Runs, keys: Seq<ElementId>, show: Show, ids: Set<ElementId>)
    requires layout(m), keys.to_set() == m.dom(), keys.no_duplicates(), bound(m, ids),
    ensures count(m, keys, show, keys.len() as int) <= usize::MAX,
{
    let n = count(m, keys, show, keys.len() as int);
    let visible = Seq::new(n, |pos: int|
        choose|id: ElementId| #[trigger] at(m, keys, show, pos, id) && covered(m, id));
    assert forall|pos: int| 0 <= pos < n implies
        at(m, keys, show, pos, #[trigger] visible[pos]) && ids.contains(visible[pos]) by {
        locate(m, keys, show, keys.len() as int, pos);
        assert(covered(m, visible[pos]));
    }
    assert forall|i: int, j: int| 0 <= i < j < n implies
        #[trigger] visible[i] != #[trigger] visible[j] by {
        if visible[i] == visible[j] {
            unique(m, keys, show, i, j, visible[i]);
        }
    }
    assert forall|id: ElementId| #[trigger] visible.to_set().contains(id) implies ids.contains(id) by {
        assert(visible.contains(id));
        assert(visible[visible.index_of(id)] == id);
    }
    visible.unique_seq_to_set();
    vstd::set_lib::lemma_len_subset(visible.to_set(), ids);
}

pub(crate) proof fn representable(
    m: Runs, roots: Seq<ElementId>, groups: &UndoneGroups<OperationId, (u64, OperationId)>,
)
    requires forest(m, roots), within_limit(m),
    ensures reindex::representable(m, roots, groups),
{
    replica_walk::complete(m, roots);
    let ids = choose|ids: Set<ElementId>| #[trigger] bound(m, ids);
    fits(m, replica_walk::keys(m, roots), reindex::current(m, groups), ids);
}

// Counting retries and rejected writes gives a bound directly on the input.
pub(crate) open spec fn total(attempts: Seq<(&TextOperation, bool)>, n: int) -> nat
    decreases n,
{
    if n <= 0 { 0 } else { total(attempts, n - 1) + inserted(*attempts[n - 1].0).len() }
}

spec fn candidates(attempts: Seq<(&TextOperation, bool)>, n: int) -> Seq<ElementId>
    decreases n,
{
    if n <= 0 { seq![] } else {
        let before = candidates(attempts, n - 1);
        let op = *attempts[n - 1].0;
        if first(attempts, n - 1) {
            before + Seq::new(inserted(op).len(), |i: int|
                ElementId { insertion: op.id, character: i as u32 })
        } else {
            before
        }
    }
}

proof fn includes(attempts: Seq<(&TextOperation, bool)>, n: int, i: int, id: ElementId)
    requires 0 <= i < n <= attempts.len(), first(attempts, i), attempts[i].0.id == id.insertion,
        id.character < inserted(*attempts[i].0).len(),
    ensures candidates(attempts, n).contains(id),
    decreases n - i,
{
    let before = candidates(attempts, n - 1);
    let all = candidates(attempts, n);
    if i == n - 1 {
        assert(all[before.len() + id.character] == id);
    } else {
        includes(attempts, n - 1, i, id);
        let j = before.index_of(id);
        assert(all[j] == id);
    }
}

proof fn size(attempts: Seq<(&TextOperation, bool)>, n: int)
    requires 0 <= n <= attempts.len(),
    ensures candidates(attempts, n).len() <= total(attempts, n),
    decreases n,
{
    if n > 0 { size(attempts, n - 1); }
}

pub(crate) proof fn cardinality(ids: Seq<ElementId>)
    ensures ids.to_set().len() <= ids.len(),
    decreases ids.len(),
{
    if ids.len() > 0 {
        let before = ids.drop_last();
        cardinality(before);
        assert(ids =~= before.push(ids.last()));
        before.lemma_push_to_set_commute(ids.last());
    } else {
        assert(ids.to_set() =~= Set::empty());
    }
}

pub(crate) proof fn from_attempts(m: Runs, attempts: Seq<(&TextOperation, bool)>, log: Log)
    requires selected(attempts, attempts.len() as int, log),
        total(attempts, attempts.len() as int) <= usize::MAX,
        forall|id: ElementId| #[trigger] covered(m, id) ==>
            log.contains_key(id.insertion) && id.character < inserted(log[id.insertion]).len(),
    ensures within_limit(m),
{
    let n = attempts.len() as int;
    let ids = candidates(attempts, n);
    size(attempts, n);
    cardinality(ids);
    assert forall|id: ElementId| #[trigger] covered(m, id) implies ids.to_set().contains(id) by {
        assert(log.contains_key(id.insertion));
        let i = choose|i: int| 0 <= i < n && #[trigger] first(attempts, i)
            && attempts[i].0.id == id.insertion && *attempts[i].0 == log[id.insertion];
        includes(attempts, n, i, id);
    }
    assert(bound(m, ids.to_set()));
}
}
