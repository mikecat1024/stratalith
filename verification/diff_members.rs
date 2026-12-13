use crate::{
    Edit, NodeId, NodeKind, OperationId, ProjectedDocument, diff::Diff, numbering::number,
    propose::{Sites, decision, history, parent}, replay_layout::walk::keys,
};
use vstd::{prelude::*, std_specs::cmp::PartialEqSpec};

verus! {
type Projection = ProjectedDocument<OperationId>;

pub(crate) open spec fn insertion(e: Edit, id: NodeId, p: Option<NodeId>, kind: NodeKind) -> bool {
    e matches Edit::InsertNode { id: x, parent: to, kind: k, .. }
        && x == id && to == p && k == kind
}

pub(crate) open spec fn represented(
    view: Projection, sites: Sites, kinds: Seq<NodeKind>, d: Diff, i: int,
) -> bool {
    let id = number(view, keys(sites), i);
    let p = parent(view, sites, i);
    let m = view.document.arena.nodes@;
    ||| d.keep().contains_key(id.0) && m.contains_key(id.0)
        && m[id.0].parent == p && m[id.0].kind.eq_spec(&kinds[i])
    ||| exists|j: int| 0 <= j < d.added().len()
        && insertion(#[trigger] d.added()[j], id, p, kinds[i])
}

// Each visit retains one original node or appends one insertion. Neither
// decision can undo an earlier visit or retain an ID outside the prefix.
proof fn prefix(view: Projection, sites: Sites, kinds: Seq<NodeKind>, h: Seq<Diff>, n: int)
    requires history(view, sites, kinds, h, sites.len() as int), 0 <= n <= sites.len(),
    ensures
        forall|i: int| 0 <= i < n ==> #[trigger] represented(view, sites, kinds, h[n], i),
        forall|id: NodeId| #[trigger] h[n].keep().contains_key(id.0) ==>
            exists|i: int| 0 <= i < n && #[trigger] number(view, keys(sites), i) == id,
    decreases n,
{
    if n == 0 { return; }
    prefix(view, sites, kinds, h, n-1);
    let a = h[n-1];
    let b = h[n];
    let x = number(view, keys(sites), n-1);
    let p = parent(view, sites, n-1);
    assert(decision(view, sites, kinds, h, n-1));
    if !a.reusable(view.document, x, p, kinds[n-1]) {
        assert(insertion(b.added()[a.added().len() as int], x, p, kinds[n-1]));
    }
    assert(represented(view, sites, kinds, b, n-1));
    assert forall|i: int| 0 <= i < n implies
        #[trigger] represented(view, sites, kinds, b, i) by {
        if i < n-1 {
            let id = number(view, keys(sites), i);
            let to = parent(view, sites, i);
            assert(represented(view, sites, kinds, a, i));
            if exists|j: int| 0 <= j < a.added().len() &&
                insertion(#[trigger] a.added()[j], id, to, kinds[i]) {
                let j = choose|j: int| 0 <= j < a.added().len() &&
                    insertion(#[trigger] a.added()[j], id, to, kinds[i]);
                assert(b.added()[j] == a.added()[j]);
            }
        }
    }
    assert forall|id: NodeId| #[trigger] b.keep().contains_key(id.0) implies
        (exists|i: int| 0 <= i < n && #[trigger] number(view, keys(sites), i) == id) by {
        if id != x {
            assert(a.keep().contains_key(id.0));
            let i = choose|i: int| 0 <= i < n-1 && #[trigger] number(view, keys(sites), i) == id;
        }
    }
}

pub(crate) proof fn members(view: Projection, sites: Sites, kinds: Seq<NodeKind>, h: Seq<Diff>)
    requires history(view, sites, kinds, h, sites.len() as int),
    ensures forall|i: int| 0 <= i < sites.len() ==>
        #[trigger] represented(view, sites, kinds, h.last(), i),
{
    prefix(view, sites, kinds, h, sites.len() as int);
    assert(h[sites.len() as int] == h.last());
}

pub(crate) proof fn retained(view: Projection, sites: Sites, kinds: Seq<NodeKind>, h: Seq<Diff>)
    requires history(view, sites, kinds, h, sites.len() as int),
    ensures forall|id: NodeId| #[trigger] h.last().keep().contains_key(id.0) ==>
        exists|i: int| 0 <= i < sites.len() && #[trigger] number(view, keys(sites), i) == id,
{
    prefix(view, sites, kinds, h, sites.len() as int);
    assert(h[sites.len() as int] == h.last());
}
}
