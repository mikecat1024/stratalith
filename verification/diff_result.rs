use crate::{
    Edit, NodeId, NodeKind, NodeMap, cuts::removals, diff::Diff, diff_live::{installed, live},
    diff_members::{insertion, members, represented}, kind_comparison::{fields, same},
    numbering::{mapped_parent, number, prefix, resolve_parent},
    projection_trace::{consistent, effect, state}, propose::{Sites, history, parent, prepared},
    remap::Change, replay_layout::walk::{keys, ordered}, replica_write::Projection,
    visible_install::aligned, write_trace::State,
};
use vstd::prelude::*;

verus! {
// The historical assignment table can contain more keys. The current
// map, in contrast, must account for exactly the live nodes.
pub(crate) open spec fn matches_site(
    view: Projection, b: State, sites: Sites, kinds: Seq<NodeKind>, i: int,
) -> bool {
    let id = number(view, keys(sites), i);
    let m = b.0.arena.nodes@;
    &&& m.contains_key(id.0) && m[id.0].parent == parent(view, sites, i)
    &&& same(m[id.0].kind, kinds[i])
    &&& b.1.contains_key(sites[i].0) && b.1[sites[i].0] == id
}

pub(crate) open spec fn exact(
    view: Projection, b: State, ids: NodeMap, sites: Sites, kinds: Seq<NodeKind>,
) -> bool {
    &&& prefix(view, keys(sites), sites.len() as int, ids)
    &&& aligned(b, ids)
    &&& forall|i: int| 0 <= i < sites.len() ==> {
        &&& #[trigger] matches_site(view, b, sites, kinds, i)
        &&& mapped_parent(view, keys(sites), sites, i, ids)
    }
    &&& forall|id: NodeId| #[trigger] b.0.arena.nodes@.contains_key(id.0) ==>
        exists|i: int| 0 <= i < sites.len() && #[trigger] number(view, keys(sites), i) == id
    &&& forall|id: NodeId| #[trigger] ids.key(id).is_some() ==>
        b.0.arena.nodes@.contains_key(id.0)
}

proof fn site(
    view: Projection, b: State, ids: NodeMap, sites: Sites, kinds: Seq<NodeKind>, d: Diff, i: int,
)
    requires
        0 <= i < sites.len(), sites.len() == kinds.len(), aligned(b, ids),
        prefix(view, keys(sites), sites.len() as int, ids),
        represented(view, sites, kinds, d, i),
        forall|id: NodeId| #[trigger] d.keep().contains_key(id.0) ==>
            b.0.arena.nodes@.contains_key(id.0)
            && b.0.arena.nodes@[id.0].kind == view.document.arena.nodes@[id.0].kind
            && b.0.arena.nodes@[id.0].parent == view.document.arena.nodes@[id.0].parent,
        forall|j: int| 0 <= j < d.added().len() ==> installed(b, #[trigger] d.added()[j]),
    ensures matches_site(view, b, sites, kinds, i),
{
    let ks = keys(sites);
    let id = number(view, ks, i);
    let p = parent(view, sites, i);
    let old = view.document.arena.nodes@;
    if !(d.keep().contains_key(id.0) && old.contains_key(id.0)
        && old[id.0].parent == p && same(old[id.0].kind, kinds[i])) {
        if old.contains_key(id.0) { fields(old[id.0].kind, kinds[i]); }
        let j = choose|j: int| 0 <= j < d.added().len()
            && insertion(#[trigger] d.added()[j], id, p, kinds[i]);
        assert(installed(b, d.added()[j]));
        fields(kinds[i], kinds[i]);
    }
    assert(b.0.arena.nodes@.contains_key(id.0));
    assert(ids.key(number(view, ks, i)) == Some(ks[i]));
    assert(ks[i] == sites[i].0);
}

proof fn no_extra(
    view: Projection, b: State, ids: NodeMap, sites: Sites, kinds: Seq<NodeKind>, id: NodeId,
)
    requires
        prefix(view, keys(sites), sites.len() as int, ids), aligned(b, ids),
        forall|i: int| 0 <= i < sites.len() ==> #[trigger] matches_site(view, b, sites, kinds, i),
        ids.key(id).is_some() || b.0.arena.nodes@.contains_key(id.0),
    ensures
        b.0.arena.nodes@.contains_key(id.0),
        exists|i: int| 0 <= i < sites.len() && #[trigger] number(view, keys(sites), i) == id,
{
    assert(ids.key(id).is_some());
    let k = ids.key(id).unwrap();
    ids.inverse(id, k);
    assert(ids.back(k).is_some());
    let ks = keys(sites);
    let i = choose|i: int| 0 <= i < sites.len() && #[trigger] ks[i] == k;
    assert(ids.back(ks[i]) == Some(number(view, ks, i)));
    assert(number(view, ks, i) == id);
    assert(matches_site(view, b, sites, kinds, i));
}

pub(crate) proof fn conclude(
    view: Projection, b: State, ids: NodeMap, sites: Sites, kinds: Seq<NodeKind>,
    edits: Seq<Edit>, changes: Option<Seq<Change>>,
)
    requires
        consistent(state(view)), consistent(b), aligned(b, ids), ordered(sites),
        prefix(view, keys(sites), sites.len() as int, ids), prepared(view, sites, kinds, edits),
        match changes {
            Some(cs) => effect(state(view), b, edits, ids.keys(), Ok(cs)),
            None => edits.len() == 0 && state(view) == b,
        },
    ensures exact(view, b, ids, sites, kinds),
{
    let h = choose|h: Seq<Diff>| #[trigger] history(view, sites, kinds, h, sites.len() as int)
        && h.last().completed(view.document, edits);
    let d = h.last();
    let cut = choose|xs: Seq<Edit>| #[trigger] removals(view.document, d.keep(), xs)
        && edits == xs + d.added();
    members(view, sites, kinds, h);
    if let Some(cs) = changes {
        live(state(view), b, ids, cut, d.added(), d.keep(), cs);
    } else {
        assert(d.added().len() == 0);
    }
    assert forall|i: int| 0 <= i < sites.len() implies {
        &&& #[trigger] matches_site(view, b, sites, kinds, i)
        &&& mapped_parent(view, keys(sites), sites, i, ids)
    } by {
        site(view, b, ids, sites, kinds, d, i);
        resolve_parent(view, keys(sites), sites, i, sites.len() as int, ids);
    }
    assert forall|id: NodeId| #[trigger] b.0.arena.nodes@.contains_key(id.0) implies
        (exists|i: int| 0 <= i < sites.len() && #[trigger] number(view, keys(sites), i) == id) by {
        no_extra(view, b, ids, sites, kinds, id);
    }
    assert forall|id: NodeId| #[trigger] ids.key(id).is_some() implies
        b.0.arena.nodes@.contains_key(id.0) by {
        no_extra(view, b, ids, sites, kinds, id);
    }
}
}
