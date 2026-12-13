#[cfg(verus_keep_ghost)]
use super::{OperationId, layout::Layout, pending::{appended, unique}, walk::{Site, keys, ordered}};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {
pub(crate) open spec fn linked(l: &Layout, xs: Seq<Site>, s: Site) -> bool {
    &&& l.links().contains_key(s.0) && l.links()[s.0] == s.1
    &&& s.1.is_some() ==> keys(xs).contains(s.1.unwrap())
}

pub(crate) open spec fn ready(l: &Layout, xs: Seq<Site>, stack: Seq<Site>) -> bool {
    &&& ordered(xs)
    &&& keys(stack).no_duplicates()
    &&& forall|i: int| 0 <= i < xs.len() ==> linked(l, xs, #[trigger] xs[i])
    &&& forall|i: int| 0 <= i < stack.len() ==> {
        let s = #[trigger] stack[i];
        linked(l, xs, s) && !keys(xs).contains(s.0)
    }
}

pub(crate) open spec fn remaining(l: &Layout, xs: Seq<Site>) -> nat {
    l.links().dom().difference(keys(xs).to_set()).len()
}

proof fn attach(
    l: &Layout, xs: Seq<Site>, before: Seq<Site>, next: Seq<Site>, parent: Option<OperationId>,
)
    requires l.valid(), ready(l, xs, before), appended(before, next, l.list(parent), parent),
        parent.is_some() ==> keys(xs).contains(parent.unwrap()),
        forall|i: int| 0 <= i < l.list(parent).len() ==> {
            let k = #[trigger] l.list(parent)[i];
            !keys(before).contains(k) && !keys(xs).contains(k)
        },
    ensures ready(l, xs, next),
{
    let children = l.list(parent);
    unique(before, next, children, parent);
    assert forall|i: int| 0 <= i < next.len() implies {
        let s = #[trigger] next[i];
        linked(l, xs, s) && !keys(xs).contains(s.0)
    } by {
        if i < before.len() {
            assert(next[i] == before[i]);
        } else {
            assert(next[i] == (children[next.len()-1-i], parent));
            assert(children.contains(next[i].0));
        }
    }
}

pub(crate) proof fn start(l: &Layout, stack: Seq<Site>)
    requires l.valid(), appended(seq![], stack, l.list(None), None),
    ensures ready(l, seq![], stack),
{
    assert(keys(seq![]) =~= Seq::<OperationId>::empty());
    attach(l, seq![], seq![], stack, None);
}

pub(crate) proof fn skip(l: &Layout, xs: Seq<Site>, stack: Seq<Site>)
    requires l.valid(), ready(l, xs, stack), stack.len() > 0,
    ensures ready(l, xs, stack.drop_last()),
{
    let rest = stack.drop_last();
    assert forall|i: int| 0 <= i < rest.len() implies {
        let s = #[trigger] rest[i];
        linked(l, xs, s) && !keys(xs).contains(s.0)
    } by {
        assert(rest[i] == stack[i]);
    }
    assert forall|i: int, j: int| 0 <= i < j < keys(rest).len() implies
        #[trigger] keys(rest)[i] != #[trigger] keys(rest)[j] by {
        assert(keys(stack)[i] != keys(stack)[j]);
    }
}

proof fn accept(l: &Layout, xs: Seq<Site>, stack: Seq<Site>)
    requires l.valid(), ready(l, xs, stack), stack.len() > 0,
    ensures
        ready(l, xs.push(stack.last()), stack.drop_last()),
        forall|x: OperationId| #[trigger] keys(xs.push(stack.last())).contains(x)
            == (keys(xs).contains(x) || x == stack.last().0),
        remaining(l, xs.push(stack.last())) < remaining(l, xs),
{
    let site = stack.last();
    let k = site.0;
    let ys = xs.push(site);
    let rest = stack.drop_last();
    assert(stack[stack.len()-1] == site);
    assert(!keys(xs).contains(k));
    assert(keys(ys) =~= keys(xs).push(k));
    assert(keys(ys).no_duplicates());
    keys(xs).lemma_push_to_set_commute(k);
    assert forall|x: OperationId| #[trigger] keys(ys).contains(x)
        == (keys(xs).contains(x) || x == k) by {
        assert(keys(ys).to_set().contains(x) == (keys(xs).to_set().contains(x) || x == k));
    }
    assert forall|i: int| 0 <= i < ys.len() && (#[trigger] ys[i]).1.is_some() implies
        exists|j: int| 0 <= j < i && (#[trigger] ys[j]).0 == ys[i].1.unwrap() by {
        let p = ys[i].1.unwrap();
        let j = if i < xs.len() {
            assert(xs[i] == ys[i]);
            choose|j: int| 0 <= j < i && (#[trigger] xs[j]).0 == xs[i].1.unwrap()
        } else {
            assert(keys(xs).contains(p));
            keys(xs).index_of(p)
        };
        assert(ys[j].0 == p);
    }
    assert forall|i: int| 0 <= i < ys.len() implies linked(l, ys, #[trigger] ys[i]) by {
        if i < xs.len() { assert(ys[i] == xs[i]); }
        assert(linked(l, xs, ys[i]));
    }
    skip(l, xs, stack);
    assert forall|i: int| 0 <= i < rest.len() implies {
        let s = #[trigger] rest[i];
        linked(l, ys, s) && !keys(ys).contains(s.0)
    } by {
        assert(keys(stack)[i] != keys(stack)[stack.len()-1]);
        assert(rest[i].0 != k);
    }
    let live = l.links().dom();
    let unseen = live.difference(keys(xs).to_set());
    assert(unseen.contains(k));
    assert(live.difference(keys(ys).to_set()) =~= unseen.remove(k));
}

// Every previously discovered non-root has a parent in xs. None can
// belong to the node that has only just been popped.
pub(crate) proof fn descend(l: &Layout, xs: Seq<Site>, stack: Seq<Site>, next: Seq<Site>)
    requires l.valid(), ready(l, xs, stack), stack.len() > 0,
        appended(stack.drop_last(), next, l.list(Some(stack.last().0)), Some(stack.last().0)),
    ensures ready(l, xs.push(stack.last()), next),
        remaining(l, xs.push(stack.last())) < remaining(l, xs),
{
    let k = stack.last().0;
    let rest = stack.drop_last();
    let ys = xs.push(stack.last());
    let children = l.list(Some(k));
    accept(l, xs, stack);
    assert(stack[stack.len()-1].0 == k);
    assert(!keys(xs).contains(k));
    assert forall|i: int| 0 <= i < children.len() implies {
        let x = #[trigger] children[i];
        !keys(rest).contains(x) && !keys(ys).contains(x)
    } by {
        let x = children[i];
        assert(children.contains(x));
        assert(l.links()[x] == Some(k));
        if keys(xs).contains(x) {
            let j = keys(xs).index_of(x);
            assert(xs[j].0 == x);
            assert(linked(l, xs, xs[j]));
        }
        if keys(rest).contains(x) {
            let j = keys(rest).index_of(x);
            assert(stack[j].0 == x);
            assert(linked(l, xs, stack[j]));
        }
        assert(x != k);
    }
    attach(l, ys, rest, next, Some(k));
}
}
