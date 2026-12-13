use crate::{
    Document, NodeId, NodeKind, NodeMap, diff::Diff, diff_priority::stays,
    diff_result::{exact, matches_site}, forest::{edge, forest}, numbering::number,
    propose::{Sites, parent}, relocate::siblings, replay_layout::walk::{keys, ordered},
    replica_write::Projection, wrap::sound, write_trace::State,
};
use vstd::prelude::*;

verus! {
// Count the preceding sites under this parent, independently of the
// planner's two counters. A missing parent denotes the root sequence.
pub(crate) open spec fn rank(view: Projection, sites: Sites, p: Option<NodeId>, n: int) -> nat
    decreases n,
{
    if n <= 0 { 0 }
    else { rank(view, sites, p, n-1) + if parent(view, sites, n-1) == p { 1nat } else { 0nat } }
}

pub(crate) open spec fn list(doc: Document, p: Option<NodeId>) -> Seq<NodeId> {
    siblings(doc.arena.nodes@, doc.blocks@, p)
}

pub(crate) open spec fn placed(view: Projection, b: State, sites: Sites, i: int) -> bool {
    let p = parent(view, sites, i);
    let pos = rank(view, sites, p, i);
    let xs = list(b.0, p);
    pos < xs.len() && xs[pos as int] == number(view, keys(sites), i)
}

pub(crate) open spec fn precedes(
    view: Projection, b: State, sites: Sites, i: int, j: int,
) -> bool {
    let p = parent(view, sites, i);
    let xs = list(b.0, p);
    xs.index_of(number(view, keys(sites), i)) < xs.index_of(number(view, keys(sites), j))
}

proof fn increasing(v: Projection, s: Sites, p: Option<NodeId>, i: int, j: int)
    requires 0 <= i < j <= s.len(), parent(v, s, i) == p,
    ensures rank(v, s, p, i) < rank(v, s, p, j),
    decreases j-i,
{
    if i < j-1 { increasing(v, s, p, i, j-1); }
}

proof fn previous(v: Projection, s: Sites, p: Option<NodeId>, n: int, r: int)
    requires 0 <= n <= s.len(), 0 <= r < rank(v, s, p, n),
    ensures exists|i: int| 0 <= i < n && parent(v, s, i) == p && #[trigger] rank(v, s, p, i) == r,
    decreases n,
{
    if r < rank(v, s, p, n-1) {
        previous(v, s, p, n-1, r);
        let i = choose|i: int| 0 <= i < n-1 && parent(v, s, i) == p && #[trigger] rank(v, s, p, i) == r;
    } else {
        assert(rank(v, s, p, n-1) == r);
    }
}

proof fn linked(doc: Document, p: Option<NodeId>, id: NodeId)
    requires sound(doc),
    ensures
        list(doc, p).no_duplicates(),
        list(doc, p).contains(id) == (doc.arena.nodes@.contains_key(id.0)
            && doc.arena.nodes@[id.0].parent == p),
{
    let m = doc.arena.nodes@;
    if let Some(x) = p {
        let d = choose|d: Map<u64, nat>| #[trigger] forest(m, d);
        assert(edge(m, x.0, id, d));
    }
}

proof fn distinct(
    v: Projection, b: State, ids: NodeMap, s: Sites, k: Seq<NodeKind>, i: int, j: int,
)
    requires exact(v, b, ids, s, k), ordered(s), 0 <= i < j < s.len(),
    ensures number(v, keys(s), i) != number(v, keys(s), j),
{
    let ks = keys(s);
    assert(ids.key(number(v, ks, i)) == Some(ks[i]));
    assert(ids.key(number(v, ks, j)) == Some(ks[j]));
}

// A missing site at its intended rank must have another sibling
// at that rank. Earlier siblings already occupy the entire prefix.
#[verifier::spinoff_prover]
proof fn displaced(
    v: Projection, b: State, ids: NodeMap, s: Sites, k: Seq<NodeKind>, i: int,
)
    requires
        exact(v, b, ids, s, k), ordered(s), sound(b.0), 0 <= i < s.len(),
        !placed(v, b, s, i),
        forall|j: int| 0 <= j < i ==> #[trigger] placed(v, b, s, j),
    ensures exists|j: int| {
        &&& i < j < s.len()
        &&& parent(v, s, j) == parent(v, s, i)
        &&& !(#[trigger] precedes(v, b, s, i, j))
        &&& !placed(v, b, s, j)
    },
{
    let p = parent(v, s, i);
    let xs = list(b.0, p);
    let ks = keys(s);
    let x = number(v, ks, i);
    let r = rank(v, s, p, i) as int;
    assert(matches_site(v, b, s, k, i));
    linked(b.0, p, x);
    assert(xs.contains(x));
    let pos = xs.index_of(x);
    if pos < r {
        previous(v, s, p, i, pos);
        let j = choose|j: int| 0 <= j < i && parent(v, s, j) == p && #[trigger] rank(v, s, p, j) == pos;
        assert(placed(v, b, s, j));
        distinct(v, b, ids, s, k, j, i);
        assert(xs[pos] == number(v, ks, j));
    }
    assert(r < pos);
    let y = xs[r];
    assert(xs.contains(y));
    linked(b.0, p, y);
    assert(b.0.arena.nodes@.contains_key(y.0));
    let j = choose|j: int| 0 <= j < s.len() && #[trigger] number(v, ks, j) == y;
    assert(matches_site(v, b, s, k, j));
    assert(parent(v, s, j) == p);
    assert(xs[xs.index_of(y)] == xs[r]);
    assert(xs.index_of(y) == r);
    if j < i {
        increasing(v, s, p, j, i);
        assert(placed(v, b, s, j));
        assert(xs[rank(v, s, p, j) as int] == xs[r]);
    }
    assert(j > i);
    increasing(v, s, p, i, j);
    if placed(v, b, s, j) {
        assert(xs[rank(v, s, p, j) as int] == xs[r]);
    }
    assert(!precedes(v, b, s, i, j));
}

// Inserted nodes occupy their final slots. The other slots are filled
// in order by retained siblings. No later retained sibling can occupy
// the first remaining slot ahead of the current one.
#[verifier::spinoff_prover]
proof fn fill(
    v: Projection, b: State, ids: NodeMap, s: Sites, k: Seq<NodeKind>, h: Seq<Diff>, n: int,
)
    requires
        exact(v, b, ids, s, k), ordered(s), sound(b.0), 0 <= n <= s.len(),
        forall|i: int| 0 <= i < s.len() && !stays(v, s, k, h, i) ==>
            #[trigger] placed(v, b, s, i),
        forall|i: int, j: int| 0 <= i < j < s.len() &&
            stays(v, s, k, h, i) && stays(v, s, k, h, j)
            && parent(v, s, i) == parent(v, s, j) ==> #[trigger] precedes(v, b, s, i, j),
    ensures forall|i: int| 0 <= i < n ==> #[trigger] placed(v, b, s, i),
    decreases n,
{
    hide(stays);
    hide(placed);
    hide(precedes);
    hide(parent);
    hide(exact);
    hide(ordered);
    hide(sound);
    if n == 0 { return; }
    let i = n-1;
    fill(v, b, ids, s, k, h, i);
    assert(placed(v, b, s, i)) by {
        if !placed(v, b, s, i) {
            displaced(v, b, ids, s, k, i);
            let j = choose|j: int| {
                &&& i < j < s.len()
                &&& parent(v, s, j) == parent(v, s, i)
                &&& !(#[trigger] precedes(v, b, s, i, j))
                &&& !placed(v, b, s, j)
            };
            assert(stays(v, s, k, h, i));
            assert(stays(v, s, k, h, j));
            assert(precedes(v, b, s, i, j));
        }
    }
    assert forall|j: int| 0 <= j < n implies #[trigger] placed(v, b, s, j) by {
        if j < i { assert(placed(v, b, s, j)); }
    }
}
}

use crate::{
    Edit, cuts::removals, diff_indices::{generated, recorded}, diff_insert::{positioned, positions},
    diff_live::relative, diff_priority::priority, projection_trace::{consistent, effect, state},
    propose::{history, prepared}, remap::Change,
};

verus! {
pub(crate) proof fn order(
    v: Projection, b: State, ids: NodeMap, s: Sites, k: Seq<NodeKind>,
    edits: Seq<Edit>, changes: Option<Seq<Change>>,
)
    requires
        consistent(state(v)), consistent(b), exact(v, b, ids, s, k), ordered(s),
        prepared(v, s, k, edits),
        match changes {
            Some(cs) => effect(state(v), b, edits, ids.keys(), Ok(cs)),
            None => edits.len() == 0 && state(v) == b,
        },
    ensures forall|i: int| 0 <= i < s.len() ==> #[trigger] placed(v, b, s, i),
{
    let h = choose|h: Seq<Diff>| #[trigger] history(v, s, k, h, s.len() as int)
        && h.last().completed(v.document, edits);
    let d = h.last();
    let cut = choose|xs: Seq<Edit>| #[trigger] removals(v.document, d.keep(), xs)
        && edits == xs + d.added();
    let add = d.added();
    generated(v, s, k, h);
    if let Some(cs) = changes {
        positions(state(v), b, ids, cut, add, d.keep(), cs);
    } else {
        assert(add.len() == 0);
    }
    assert forall|i: int| 0 <= i < s.len() && !stays(v, s, k, h, i) implies
        #[trigger] placed(v, b, s, i) by {
        assert(recorded(v, s, k, h, i));
        let p = parent(v, s, i);
        let id = number(v, keys(s), i);
        let e = Edit::InsertNode { id, parent: p, index: h[i].at(p).0, kind: k[i] };
        assert(add.contains(e));
        assert(add[add.index_of(e)] == e);
        assert(positioned(b, e));
    }
    assert forall|i: int, j: int| 0 <= i < j < s.len() &&
        stays(v, s, k, h, i) && stays(v, s, k, h, j)
        && parent(v, s, i) == parent(v, s, j) implies #[trigger] precedes(v, b, s, i, j) by {
        priority(v, s, k, h, i, j);
        if let Some(cs) = changes {
            relative(state(v), b, ids, cut, add, d.keep(), cs, parent(v, s, i),
                number(v, keys(s), i), number(v, keys(s), j));
        }
    }
    fill(v, b, ids, s, k, h, s.len() as int);
}
}
