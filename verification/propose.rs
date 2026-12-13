use crate::{
    Edit, NodeId, NodeKind, NodeMap, diff::Diff,
    diff_budget::{added, amount, prefixed}, diff_members, numbering::{number, prefix},
    projection_trace::{consistent, state}, replay_layout::walk::{Site, keys},
    replica_write::Projection, structural_width::budget, visible_after::kept, visible_install::retains,
};
use vstd::prelude::*;

verus! {
pub(crate) type Sites = Seq<Site>;

pub(crate) open spec fn parent(view: Projection, sites: Sites, i: int) -> Option<NodeId> {
    let ks = keys(sites);
    match sites[i].1 {
        None => None,
        Some(k) => Some(number(view, ks, ks.index_of(k))),
    }
}

pub(crate) open spec fn decision(
    view: Projection, sites: Sites, kinds: Seq<NodeKind>, h: Seq<Diff>, i: int,
) -> bool {
    h[i].advanced(h[i+1], view.document, number(view, keys(sites), i),
        parent(view, sites, i), kinds[i])
}

pub(crate) open spec fn history(
    view: Projection, sites: Sites, kinds: Seq<NodeKind>, h: Seq<Diff>, n: int,
) -> bool {
    &&& 0 <= n <= sites.len() && h.len() == n+1
    &&& kinds.len() == n || kinds.len() == sites.len()
    &&& h[0].empty()
    &&& forall|i: int| 0 <= i <= n ==> (#[trigger] h[i]).valid(view.document)
    &&& forall|i: int| 0 <= i < n ==> #[trigger] decision(view, sites, kinds, h, i)
}

pub(crate) open spec fn prepared(
    view: Projection, sites: Sites, kinds: Seq<NodeKind>, edits: Seq<Edit>,
) -> bool {
    exists|h: Seq<Diff>| #[trigger] history(view, sites, kinds, h, sites.len() as int)
        && h.last().completed(view.document, edits)
}

// No parent can have more earlier siblings than the whole visited prefix.
// The bound on text growth uses all requested kinds, including retained ones.
pub(crate) open spec fn bounded(d: Diff, kinds: Seq<NodeKind>, n: int) -> bool {
    &&& forall|p| (#[trigger] d.at(p)).0 <= n
    &&& budget(d.added(), 0) <= amount(kinds, n)
}

proof fn unchanged_amount(kinds: Seq<NodeKind>, kind: NodeKind, n: int)
    requires 0 <= n <= kinds.len(),
    ensures amount(kinds.push(kind), n) == amount(kinds, n),
    decreases n,
{
    if n > 0 {
        unchanged_amount(kinds, kind, n-1);
        assert(kinds.push(kind)[n-1] == kinds[n-1]);
    }
}

pub(crate) proof fn step(
    view: Projection, sites: Sites, kinds: Seq<NodeKind>, h: Seq<Diff>, n: int, d: Diff,
    kind: NodeKind,
)
    requires
        history(view, sites, kinds, h, n), n < sites.len(), kinds.len() == n,
        bounded(h.last(), kinds, n),
        d.valid(view.document), h.last().advanced(d, view.document, number(view, keys(sites), n),
            parent(view, sites, n), kind),
    ensures history(view, sites, kinds.push(kind), h.push(d), n+1),
        bounded(d, kinds.push(kind), n+1),
{
    let path = h.push(d);
    let next = kinds.push(kind);
    let old = h.last();
    let id = number(view, keys(sites), n);
    let p = parent(view, sites, n);
    unchanged_amount(kinds, kind, n);
    assert(next[n] == kind);
    assert(amount(next, n+1) == amount(kinds, n) + crate::cursor::node_width(kind));
    if !old.reusable(view.document, id, p, kind) {
        added(old.added(), Edit::InsertNode { id, parent: p, index: old.at(p).0, kind });
    }
    assert forall|q| (#[trigger] d.at(q)).0 <= n+1 by {
        assert(old.at(q).0 <= n);
    }
    assert forall|i: int| 0 <= i <= n+1 implies (#[trigger] path[i]).valid(view.document) by {
        if i <= n { assert(path[i] == h[i]); }
    }
    assert forall|i: int| 0 <= i < n+1 implies #[trigger] decision(view, sites, next, path, i) by {
        if i < n {
            assert(next[i] == kinds[i]);
            assert(decision(view, sites, kinds, h, i));
        } else {
            assert(path[i] == old);
            assert(path[i+1] == d);
        }
    }
}

// A retained old node must have been visited. It cannot be one of the
// fresh bindings, whose IDs are above every ID in the original tree.
pub(crate) proof fn coverage(
    view: Projection, sites: Sites, kinds: Seq<NodeKind>, edits: Seq<Edit>, ids: NodeMap,
)
    requires consistent(state(view)), prepared(view, sites, kinds, edits),
        prefix(view, keys(sites), sites.len() as int, ids),
    ensures retains(state(view), edits, keys(sites)),
{
    let h = choose|h: Seq<Diff>| #[trigger] history(view, sites, kinds, h, sites.len() as int)
        && h.last().completed(view.document, edits);
    diff_members::retained(view, sites, kinds, h);
    let ks = keys(sites);
    assert forall|id: NodeId| #[trigger] kept(view.document, edits, id) implies
        (exists|k| #[trigger] view.known@.contains_key(k) && view.known@[k] == id && ks.contains(k)) by {
        assert(h.last().keep().contains_key(id.0));
        let i = choose|i: int| 0 <= i < sites.len() && #[trigger] number(view, ks, i) == id;
        assert(ks.contains(ks[i]));
        assert(id.0 < view.document.arena.next_id);
        assert(view.known@.contains_key(ks[i]));
    }
}

pub(crate) proof fn finish(
    view: Projection, sites: Sites, kinds: Seq<NodeKind>, h: Seq<Diff>,
    edits: Seq<Edit>, ids: NodeMap,
)
    requires
        consistent(state(view)), history(view, sites, kinds, h, sites.len() as int),
        bounded(h.last(), kinds, sites.len() as int),
        prefix(view, keys(sites), sites.len() as int, ids),
        h.last().completed(view.document, edits),
    ensures
        prepared(view, sites, kinds, edits), retains(state(view), edits, keys(sites)),
        budget(edits, 0) <= amount(kinds, kinds.len() as int),
{
    let d = h.last();
    let cut = choose|xs: Seq<Edit>| #[trigger] crate::cuts::removals(view.document, d.keep(), xs)
        && edits == xs + d.added();
    prefixed(view.document, d.keep(), cut, d.added());
    assert(kinds.len() == sites.len());
    assert(prepared(view, sites, kinds, edits));
    coverage(view, sites, kinds, edits, ids);
}
}
