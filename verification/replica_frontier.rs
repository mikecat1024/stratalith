use crate::attachment::forest;
use crate::attachment_order::sorted;
use crate::attachment_parent::{edge, sole};
use crate::attachment_rank::{all_reachable, root_path};
use crate::element::ElementId;
use crate::run_map::Runs;
use crate::sibling_order::laws;
use vstd::prelude::*;

verus! {
pub(crate) open spec fn discovered(
    m: Runs, roots: Seq<ElementId>, done: Set<ElementId>, k: ElementId,
) -> bool {
    roots.contains(k) || exists|p: ElementId| done.contains(p) && #[trigger] edge(m, roots, Some(p), k)
}

pub(crate) open spec fn frontier(
    m: Runs, roots: Seq<ElementId>, done: Set<ElementId>, todo: Seq<ElementId>,
) -> bool {
    &&& done.subset_of(m.dom())
    &&& todo.no_duplicates()
    &&& forall|k: ElementId| #[trigger] todo.contains(k) ==> m.contains_key(k) && !done.contains(k)
    &&& forall|k: ElementId| #[trigger] m.contains_key(k) ==>
        (done.contains(k) || todo.contains(k)) == discovered(m, roots, done, k)
}

proof fn siblings(m: Runs, xs: Seq<ElementId>)
    requires sorted(m, xs),
    ensures xs.no_duplicates(), forall|k: ElementId| #[trigger] xs.contains(k) ==> m.contains_key(k),
{
    assert forall|i: int, j: int| 0 <= i < j < xs.len() implies
        #[trigger] xs[i] != #[trigger] xs[j] by {
        let x = (xs[i], m[xs[i]].timestamp);
        laws(x, x, x);
    }
    assert forall|k: ElementId| #[trigger] xs.contains(k) implies m.contains_key(k) by {
        let i = xs.index_of(k);
        assert(m.contains_key(xs[i]));
    }
}

pub(crate) proof fn start(m: Runs, roots: Seq<ElementId>)
    requires forest(m, roots),
    ensures frontier(m, roots, Set::empty(), roots),
{
    siblings(m, roots);
}

// A child of the popped run cannot have been discovered through any other link.
proof fn fresh_children(
    m: Runs, roots: Seq<ElementId>, done: Set<ElementId>, todo: Seq<ElementId>, p: ElementId,
)
    requires forest(m, roots), frontier(m, roots, done, todo), todo.contains(p),
    ensures m[p].children@.no_duplicates(),
        forall|k: ElementId| #[trigger] m[p].children@.contains(k) ==>
            m.contains_key(k) && !done.contains(k) && !todo.contains(k),
{
    let children = m[p].children@;
    siblings(m, children);
    assert forall|k: ElementId| #[trigger] children.contains(k) implies
        m.contains_key(k) && !done.contains(k) && !todo.contains(k) by {
        assert(m.contains_key(k));
        let q = choose|q: Option<ElementId>| #[trigger] sole(m, roots, k, q);
        assert(edge(m, roots, Some(p), k));
        assert(q == Some(p));
        assert(!edge(m, roots, None, k));
        if done.contains(k) || todo.contains(k) {
            assert(discovered(m, roots, done, k));
            let other = choose|other: ElementId| done.contains(other)
                && #[trigger] edge(m, roots, Some(other), k);
            assert(other == p);
        }
    }
}

proof fn append_fresh(rest: Seq<ElementId>, children: Seq<ElementId>)
    requires rest.no_duplicates(), children.no_duplicates(),
        forall|k: ElementId| #[trigger] children.contains(k) ==> !rest.contains(k),
    ensures (rest + children).no_duplicates(),
        forall|k: ElementId| #[trigger] (rest + children).contains(k) ==
            (rest.contains(k) || children.contains(k)),
{
    let next = rest + children;
    assert forall|i: int, j: int| 0 <= i < j < next.len() implies
        #[trigger] next[i] != #[trigger] next[j] by {
        if j < rest.len() {
            assert(rest[i] != rest[j]);
        } else {
            assert(next[j] == children[j - rest.len()]);
            if i < rest.len() {
                assert(rest.contains(next[i]));
                assert(children.contains(next[j]));
            } else {
                assert(next[i] == children[i - rest.len()]);
            }
        }
    }
    assert forall|k: ElementId| #[trigger] next.contains(k) ==
        (rest.contains(k) || children.contains(k)) by {
        vstd::seq_lib::lemma_seq_concat_contains_all_elements(rest, children, k);
    }
}

pub(crate) proof fn step(
    m: Runs, roots: Seq<ElementId>, done: Set<ElementId>, todo: Seq<ElementId>,
)
    requires forest(m, roots), frontier(m, roots, done, todo), todo.len() > 0,
    ensures m.contains_key(todo.last()), !done.contains(todo.last()),
        frontier(m, roots, done.insert(todo.last()), todo.drop_last() + m[todo.last()].children@),
{
    hide(forest);
    let p = todo.last();
    let rest = todo.drop_last();
    let children = m[p].children@;
    let next = rest + children;
    let seen = done.insert(p);
    assert(todo.contains(p));
    fresh_children(m, roots, done, todo, p);
    assert forall|k: ElementId| #[trigger] rest.contains(k) implies todo.contains(k) && k != p by {
        let i = rest.index_of(k);
        assert(todo[i] == k);
    }
    assert forall|i: int, j: int| 0 <= i < j < rest.len() implies
        #[trigger] rest[i] != #[trigger] rest[j] by {
        assert(todo[i] != todo[j]);
    }
    assert forall|k: ElementId| #[trigger] children.contains(k) implies !rest.contains(k) by {
        assert(!todo.contains(k));
    }
    append_fresh(rest, children);
    assert forall|k: ElementId| #[trigger] next.contains(k) implies m.contains_key(k) && !seen.contains(k) by {}
    assert forall|k: ElementId| #[trigger] m.contains_key(k) implies
        (seen.contains(k) || next.contains(k)) == discovered(m, roots, seen, k) by {
        if todo.contains(k) && k != p {
            let i = todo.index_of(k);
            assert(i < rest.len());
            assert(rest[i] == k);
        }
        if children.contains(k) { assert(edge(m, roots, Some(p), k)); }
        if discovered(m, roots, done, k) && !roots.contains(k) {
            let q = choose|q: ElementId| done.contains(q) && #[trigger] edge(m, roots, Some(q), k);
            assert(seen.contains(q));
        }
        if discovered(m, roots, seen, k) && !roots.contains(k) {
            let q = choose|q: ElementId| seen.contains(q) && #[trigger] edge(m, roots, Some(q), k);
            if q == p { assert(children.contains(k)); } else { assert(done.contains(q)); }
        }
    }
}

proof fn visited(
    m: Runs, roots: Seq<ElementId>, done: Set<ElementId>, k: ElementId, path: Seq<ElementId>, i: int,
)
    requires frontier(m, roots, done, seq![]), root_path(m, roots, k, path), 0 <= i < path.len(),
    ensures done.contains(path[i]),
    decreases i,
{
    assert(m.contains_key(path[i]));
    if i > 0 {
        visited(m, roots, done, k, path, i - 1);
        assert(edge(m, roots, Some(path[i - 1]), path[i]));
    }
    assert(discovered(m, roots, done, path[i]));
}

pub(crate) proof fn finish(m: Runs, roots: Seq<ElementId>, done: Set<ElementId>)
    requires forest(m, roots), frontier(m, roots, done, seq![]),
    ensures done == m.dom(),
{
    all_reachable(m, roots);
    assert forall|k: ElementId| #[trigger] m.contains_key(k) implies done.contains(k) by {
        let path = choose|path: Seq<ElementId>| #[trigger] root_path(m, roots, k, path);
        visited(m, roots, done, k, path, path.len() - 1);
    }
    assert(done =~= m.dom());
}
}
