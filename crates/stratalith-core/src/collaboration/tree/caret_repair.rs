use super::{OperationId, walk::Site};
use std::collections::BTreeSet;
#[cfg(verus_keep_ghost)]
use super::walk::{keys, ordered};
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, std_specs::btree::*};

#[cfg(verus_keep_ghost)]
verus! {
broadcast use {
    vstd::std_specs::btree::lemma_btree_set_contains_ensures_if_obeys_cmp_concrete_eq,
    vstd::std_specs::btree::lemma_btree_set_insert_ensures_if_obeys_cmp_concrete_eq,
};

pub(crate) open spec fn in_subtree(xs: Seq<Site>, caret: OperationId, i: int) -> bool
    decreases i,
{
    0 <= i < xs.len() && (xs[i].0 == caret || (xs[i].1.is_some() &&
        exists|j: int| 0 <= j < i && (#[trigger] xs[j]).0 == xs[i].1.unwrap()
            && in_subtree(xs, caret, j)))
}

pub(crate) open spec fn survivors(xs: Seq<Site>, caret: OperationId, n: int) -> Seq<Site>
    decreases n,
{
    if n <= 0 { Seq::empty() } else {
        let before = survivors(xs, caret, n-1);
        if in_subtree(xs, caret, n-1) { before } else { before.push(xs[n-1]) }
    }
}

pub(crate) open spec fn repaired(xs: Seq<Site>, caret: OperationId) -> Seq<Site> {
    survivors(xs, caret, xs.len() as int).push((caret, None))
}

spec fn present(xs: Seq<Site>, id: OperationId) -> bool {
    exists|i: int| 0 <= i < xs.len() && (#[trigger] xs[i]).0 == id
}

proof fn fresh(xs: Seq<Site>, i: int, j: int)
    requires ordered(xs), 0 <= i < j < xs.len(),
    ensures xs[i].0 != xs[j].0,
{
    assert(keys(xs)[i] == xs[i].0 && keys(xs)[j] == xs[j].0);
}

proof fn append(xs: Seq<Site>, site: Site)
    requires ordered(xs), !present(xs, site.0),
        site.1.is_some() ==> present(xs, site.1.unwrap()),
    ensures ordered(xs.push(site)),
{
    let ys = xs.push(site);
    let n = xs.len() as int;
    assert(keys(ys) =~= keys(xs).push(site.0));
    assert forall|i: int, j: int| 0 <= i < j < ys.len() implies
        #[trigger] keys(ys)[i] != #[trigger] keys(ys)[j] by {
        if j == n {
            assert(keys(ys)[i] == xs[i].0);
        } else { fresh(xs, i, j); }
    }
    assert(keys(ys).no_duplicates());
    assert forall|i: int| 0 <= i < ys.len() && (#[trigger] ys[i]).1.is_some()
        implies exists|j: int| 0 <= j < i && (#[trigger] ys[j]).0 == ys[i].1.unwrap() by {
        if i < n { assert(xs[i].1.is_some()); }
        let j = choose|j: int| 0 <= j < i && (#[trigger] xs[j]).0 == ys[i].1.unwrap();
        assert(ys[j].0 == ys[i].1.unwrap());
    }
}

proof fn retained(xs: Seq<Site>, caret: OperationId, n: int)
    requires ordered(xs), 0 <= n <= xs.len(),
    ensures ({
        let ys = survivors(xs, caret, n);
        &&& ordered(ys)
        &&& !present(ys, caret)
        &&& forall|i: int| 0 <= i < n && !in_subtree(xs, caret, i)
            ==> present(ys, (#[trigger] xs[i]).0)
        &&& forall|j: int| #![trigger ys[j]] 0 <= j < ys.len() ==>
            exists|i: int| 0 <= i < n && (#[trigger] xs[i]).0 == ys[j].0
    }),
    decreases n,
{
    if n > 0 {
        let k = n-1;
        retained(xs, caret, k);
        let ys = survivors(xs, caret, k);
        if !in_subtree(xs, caret, k) {
            if present(ys, xs[k].0) {
                let j = choose|j: int| 0 <= j < ys.len() && (#[trigger] ys[j]).0 == xs[k].0;
                let i = choose|i: int| 0 <= i < k && (#[trigger] xs[i]).0 == ys[j].0;
                fresh(xs, i, k);
            }
            if xs[k].1.is_some() {
                let i = choose|i: int| 0 <= i < k && (#[trigger] xs[i]).0 == xs[k].1.unwrap();
                assert(!in_subtree(xs, caret, i));
                assert(present(ys, xs[i].0));
            }
            append(ys, xs[k]);
            let zs = ys.push(xs[k]);
            assert forall|i: int| 0 <= i < n && !in_subtree(xs, caret, i) implies
                present(zs, (#[trigger] xs[i]).0) by {
                if i == k { assert(zs[ys.len() as int] == xs[k]); }
                else {
                    let j = choose|j: int| 0 <= j < ys.len() && (#[trigger] ys[j]).0 == xs[i].0;
                    assert(zs[j].0 == xs[i].0);
                }
            }
            assert forall|j: int| #![trigger zs[j]] 0 <= j < zs.len() implies
                exists|i: int| 0 <= i < n && (#[trigger] xs[i]).0 == zs[j].0 by {
                if j == ys.len() { assert(zs[j] == xs[k]); }
                else {
                    let i = choose|i: int| 0 <= i < k && (#[trigger] xs[i]).0 == ys[j].0;
                    assert(zs[j].0 == xs[i].0);
                }
            }
        }
    }
}

spec fn classified(xs: Seq<Site>, caret: OperationId, n: int, cut: Set<OperationId>) -> bool {
    forall|i: int| 0 <= i < n ==> cut.contains((#[trigger] xs[i]).0) == in_subtree(xs, caret, i)
}

proof fn advance(xs: Seq<Site>, caret: OperationId, n: int, cut: Set<OperationId>)
    requires ordered(xs), 0 <= n < xs.len(), classified(xs, caret, n, cut),
    ensures
        in_subtree(xs, caret, n) == (xs[n].0 == caret ||
            (xs[n].1.is_some() && cut.contains(xs[n].1.unwrap()))),
        in_subtree(xs, caret, n) ==> classified(xs, caret, n+1, cut.insert(xs[n].0)),
        !in_subtree(xs, caret, n) && !cut.contains(xs[n].0) ==> classified(xs, caret, n+1, cut),
{
    if xs[n].1.is_some() {
        let p = xs[n].1.unwrap();
        let i = choose|i: int| 0 <= i < n && (#[trigger] xs[i]).0 == p;
        assert(cut.contains(p) == in_subtree(xs, caret, i));
    }
    if in_subtree(xs, caret, n) {
        assert forall|i: int| 0 <= i < n+1 implies
            cut.insert(xs[n].0).contains((#[trigger] xs[i]).0) == in_subtree(xs, caret, i) by {
            if i < n { fresh(xs, i, n); }
        }
    }
}
}

// A peer may have changed the caret paragraph into a parent block.
// Its children belong to the old layout. Parents appear first, so checking
// the direct parent suffices to exclude an entire subtree in one pass.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires ordered(old(visible)@),
    ensures ordered(final(visible)@), final(visible)@ == repaired(old(visible)@, caret),
))]
pub(super) fn repair(visible: &mut Vec<Site>, caret: OperationId) {
    let mut cut = BTreeSet::new();
    let mut read = 0;
    let mut write = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            ordered(old(visible)@), btree_set_wf(&cut),
            classified(old(visible)@, caret, read as int, cut@),
            write <= read <= visible.len(), visible.len() == old(visible)@.len(),
            visible@.take(write as int) == survivors(old(visible)@, caret, read as int),
            forall|i: int| read <= i < visible.len() ==> #[trigger] visible@[i] == old(visible)@[i],
            forall|i: int| read <= i < visible.len() ==> !cut@.contains((#[trigger] old(visible)@[i]).0),
        decreases visible.len() - read,
    ))]
    while read < visible.len() {
        let (id, parent) = visible[read];
        #[cfg(verus_keep_ghost)]
        proof! {
            crate::operation_order::order_laws();
            crate::operation_order::pair(id, caret);
            advance(old(visible)@, caret, read as int, cut@);
        }
        let removed_parent = match parent {
            Some(p) => cut.contains(&p),
            None => false,
        };
        if id == caret || removed_parent {
            cut.insert(id);
            #[cfg(verus_keep_ghost)]
            proof! {
                assert forall|i: int| read < i < visible.len() implies
                    !cut@.contains((#[trigger] old(visible)@[i]).0) by {
                    fresh(old(visible)@, read as int, i);
                }
            }
        } else {
            if write != read {
                visible.swap(write, read);
            }
            write += 1;
        }
        read += 1;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(visible@.take(write as int) =~= survivors(old(visible)@, caret, read as int));
        }
    }
    visible.truncate(write);
    #[cfg(verus_keep_ghost)]
    proof! {
        retained(old(visible)@, caret, read as int);
        append(visible@, (caret, None));
    }
    visible.push((caret, None));
}
