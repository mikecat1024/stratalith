use crate::{
    DocumentError, Edit, NodeId, NodeKind, NodeMap, diff::Diff,
    diff_budget::{added, amount, prefixed}, diff_members, numbering::{bind, cursor, number, prefix, resolve_parent},
    projection_trace::{consistent, state}, rebind::parent_id,
    replay_layout::walk::{Site, keys, ordered}, replica_write::Projection,
    structural_width::budget, unissued::supply, visible_after::kept, visible_install::retains,
};
use vstd::{prelude::*, std_specs::iter::IteratorSpec};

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
    &&& 0 <= n <= sites.len() && sites.len() == kinds.len() && h.len() == n+1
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
spec fn bounded(d: Diff, kinds: Seq<NodeKind>, n: int) -> bool {
    &&& forall|p| (#[trigger] d.at(p)).0 <= n
    &&& budget(d.added(), 0) <= amount(kinds, n)
}

proof fn step(
    view: Projection, sites: Sites, kinds: Seq<NodeKind>, h: Seq<Diff>, n: int, d: Diff,
)
    requires
        history(view, sites, kinds, h, n), n < sites.len(), bounded(h.last(), kinds, n),
        d.valid(view.document), h.last().advanced(d, view.document, number(view, keys(sites), n),
            parent(view, sites, n), kinds[n]),
    ensures history(view, sites, kinds, h.push(d), n+1), bounded(d, kinds, n+1),
{
    let path = h.push(d);
    let old = h.last();
    let id = number(view, keys(sites), n);
    let p = parent(view, sites, n);
    if !old.reusable(view.document, id, p, kinds[n]) {
        added(old.added(), Edit::InsertNode { id, parent: p, index: old.at(p).0, kind: kinds[n] });
    }
    assert forall|q| (#[trigger] d.at(q)).0 <= n+1 by {
        assert(old.at(q).0 <= n);
    }
    assert forall|i: int| 0 <= i <= n+1 implies (#[trigger] path[i]).valid(view.document) by {
        if i <= n { assert(path[i] == h[i]); }
    }
    assert forall|i: int| 0 <= i < n+1 implies #[trigger] decision(view, sites, kinds, path, i) by {
        if i < n { assert(decision(view, sites, kinds, h, i)); }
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

// Consume the same parent lookup, binding and diff calls as the production
// visitor. The input kinds are the concrete values at the callback boundary.
#[verifier::spinoff_prover]
#[verifier::rlimit(20)]
pub(crate) fn build(view: &Projection, sites: &[Site], kinds: Vec<NodeKind>)
    -> (r: Result<(Vec<Edit>, NodeMap), (usize, DocumentError)>)
    requires
        view.can_lookup(), consistent(state(*view)), ordered(sites@), kinds.len() == sites.len(),
    ensures match r {
        Ok((edits, ids)) => {
            &&& prepared(*view, sites@, kinds@, edits@)
            &&& prefix(*view, keys(sites@), sites.len() as int, ids)
            &&& retains(state(*view), edits@, keys(sites@))
            &&& budget(edits@, 0) <= amount(kinds@, kinds.len() as int)
        },
        Err((i, e)) => {
            &&& i < sites.len() && e == DocumentError::NodeIdExhausted
            &&& cursor(*view, keys(sites@), i as int) == u64::MAX
            &&& view.lookup(sites@[i as int].0).is_none()
        },
    },
{
    // Only step needs to expand the retention decision. The loop uses
    // its prefix contract while advancing the ID and kind iterators.
    hide(decision);
    hide(Diff::advanced);
    let mut ids = NodeMap::default();
    let mut fresh = view.unissued_node_ids();
    let mut diff = Diff::new(view);
    let ghost ks = keys(sites@);
    let ghost mut h = seq![diff];
    let mut iter = kinds.into_iter();
    let mut i = 0;
    while i < sites.len()
        invariant
            i <= sites.len(), view.can_lookup(), consistent(state(*view)), ordered(sites@),
            ks == keys(sites@), prefix(*view, ks, i as int, ids),
            supply(fresh, cursor(*view, ks, i as int) as u64),
            iter.obeys_prophetic_iter_laws(), iter.remaining() == kinds@.skip(i as int),
            history(*view, sites@, kinds@, h, i as int), diff == h.last(),
            diff.valid(view.document), bounded(diff, kinds@, i as int),
        decreases sites.len() - i,
    {
        let site = sites[i];
        let kind = iter.next().unwrap();
        proof { resolve_parent(*view, ks, sites@, i as int, i as int, ids); }
        let p = parent_id(&ids, site.1).unwrap();
        assert(p == parent(*view, sites@, i as int));
        let id = match bind(view, &mut ids, site.0, &mut fresh, Ghost(ks), i) {
            Ok(id) => id,
            Err(e) => return Err((i, e)),
        };
        assert(diff.at(p).0 <= i);
        diff.visit(view, id, p, kind).unwrap();
        proof {
            step(*view, sites@, kinds@, h, i as int, diff);
            h = h.push(diff);
        }
        i += 1;
    }
    let edits = diff.finish(view);
    proof {
        let d = h.last();
        let cut = choose|xs| #[trigger] crate::cuts::removals(view.document, d.keep(), xs)
            && edits@ == xs + d.added();
        prefixed(view.document, d.keep(), cut, d.added());
        assert(prepared(*view, sites@, kinds@, edits@));
        coverage(*view, sites@, kinds@, edits@, ids);
    }
    Ok((edits, ids))
}
}
