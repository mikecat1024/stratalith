use crate::attachment::{attached, forest, ids};
use crate::attachment_order::{ordered, sorted};
use crate::attachment_parent::sole;
use crate::element::ElementId;
use crate::registration::piece;
use crate::run_map::Runs;
use vstd::prelude::*;

verus! {
pub(crate) open spec fn ranked(m: Runs, rank: spec_fn(ElementId) -> nat) -> bool {
    forall|k: ElementId, i: int| m.contains_key(k) && 0 <= i < m[k].children@.len() ==>
        rank(k) < rank(#[trigger] m[k].children@[i])
}

pub(crate) open spec fn acyclic(m: Runs) -> bool {
    exists|rank: spec_fn(ElementId) -> nat| #[trigger] ranked(m, rank)
}

pub(crate) open spec fn root_path(
    m: Runs, roots: Seq<ElementId>, k: ElementId, path: Seq<ElementId>,
) -> bool {
    &&& path.len() > 0
    &&& path.last() == k
    &&& roots.contains(path[0])
    &&& forall|i: int| 0 <= i < path.len() ==> {
        &&& m.contains_key(#[trigger] path[i])
        &&& i > 0 ==> m[path[i - 1]].children@.contains(path[i])
    }
}

pub(crate) open spec fn reachable(m: Runs, roots: Seq<ElementId>, k: ElementId) -> bool {
    exists|path: Seq<ElementId>| #[trigger] root_path(m, roots, k, path)
}

proof fn follow_parent(m: Runs, roots: Seq<ElementId>, k: ElementId, rank: spec_fn(ElementId) -> nat)
    requires forest(m, roots), ranked(m, rank), m.contains_key(k),
    ensures reachable(m, roots, k),
    decreases rank(k),
{
    let parent = choose|p: Option<ElementId>| #[trigger] sole(m, roots, k, p);
    if let Some(p) = parent {
        let i = choose|i: int| 0 <= i < m[p].children@.len() && m[p].children@[i] == k;
        assert(rank(p) < rank(m[p].children@[i]));
        follow_parent(m, roots, p, rank);
        let path = choose|path: Seq<ElementId>| #[trigger] root_path(m, roots, p, path);
        let next = path.push(k);
        assert forall|j: int| 0 <= j < next.len() implies {
            &&& m.contains_key(#[trigger] next[j])
            &&& j > 0 ==> m[next[j - 1]].children@.contains(next[j])
        } by {
            if j == path.len() {
                assert(next[j - 1] == p);
            } else {
                assert(next[j] == path[j]);
            }
        }
        assert(root_path(m, roots, k, next));
    } else {
        assert(root_path(m, roots, k, seq![k]));
    }
}

pub(crate) proof fn all_reachable(m: Runs, roots: Seq<ElementId>)
    requires forest(m, roots),
    ensures forall|k: ElementId| #[trigger] m.contains_key(k) ==> reachable(m, roots, k),
{
    let rank = choose|rank: spec_fn(ElementId) -> nat| #[trigger] ranked(m, rank);
    assert forall|k: ElementId| #[trigger] m.contains_key(k) implies reachable(m, roots, k) by {
        follow_parent(m, roots, k, rank);
    }
}

pub(crate) proof fn empty()
    ensures acyclic(Map::empty()),
{
    assert(ranked(Map::empty(), |_: ElementId| 0nat));
}

pub(crate) proof fn preserve(
    a: Runs, roots: Seq<ElementId>, b: Runs, out: Seq<ElementId>,
    parent: Option<ElementId>, first: ElementId, time: u64, text: Seq<char>, pos: usize,
)
    requires acyclic(a), ordered(a, roots), attached(a, roots, b, out, parent, first, time, text, pos),
    ensures acyclic(b),
{
    let rank = choose|rank: spec_fn(ElementId) -> nat| #[trigger] ranked(a, rank);
    // Keep all old ranks. Each new chunk starts strictly after its
    // predecessor, so its first scalar index orders the new chain.
    let base = match parent { Some(p) => rank(p) + 1, None => 0nat };
    let next = |id: ElementId| if id.insertion == first.insertion {
        base + id.character as nat
    } else {
        rank(id)
    };
    assert forall|k: ElementId, i: int| b.contains_key(k) && 0 <= i < b[k].children@.len()
        implies next(k) < next(#[trigger] b[k].children@[i]) by {
        let child = b[k].children@[i];
        if k.insertion == first.insertion {
            assert(piece(k, b[k], text, time));
            assert(i == 0);
            assert(child.character == k.character + b[k].len);
        } else {
            assert(a.contains_key(k));
            assert(sorted(a, a[k].children@));
            assert(b[k].children@ == ids(b, out, Some(k)));
            if parent == Some(k) && i == pos {
                assert(child == first);
            } else {
                let j = if parent == Some(k) && i > pos { i-1 } else { i };
                assert(0 <= j < a[k].children@.len());
                assert(child == a[k].children@[j]);
                assert(a.contains_key(child));
                assert(rank(k) < rank(child));
            }
        }
    }
    assert(ranked(b, next));
}

pub(crate) proof fn split(
    a: Runs, b: Runs, roots: Seq<ElementId>, key: ElementId, cut: ElementId,
)
    requires crate::run_map::divided(a, b, key, cut), ordered(a, roots), acyclic(a),
    ensures acyclic(b),
{
    let rank = choose|rank: spec_fn(ElementId) -> nat| #[trigger] ranked(a, rank);
    // Doubling leaves a rank between the left run and all its former children.
    let next = |k: ElementId| if k == cut { 2nat * rank(key) + 1 } else { 2nat * rank(k) };
    assert forall|k: ElementId, i: int| b.contains_key(k) && 0 <= i < b[k].children@.len()
        implies next(k) < next(#[trigger] b[k].children@[i]) by {
        let child = b[k].children@[i];
        if k == key {
            assert(i == 0 && child == cut);
        } else {
            let source = if k == cut { key } else { k };
            assert(a.contains_key(source));
            assert(sorted(a, a[source].children@));
            assert(b[k].children@ == a[source].children@);
            assert(child == a[source].children@[i]);
            assert(a.contains_key(child));
            assert(child != cut);
            assert(rank(source) < rank(child));
        }
    }
    assert(ranked(b, next));
}
}
