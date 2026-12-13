use crate::{
    Edit, NodeKind, diff::Diff, diff_insert::{ascending, earlier}, diff_order::rank,
    numbering::number, propose::{Sites, decision, history, parent}, replay_layout::walk::keys,
    replica_write::Projection,
};
use vstd::prelude::*;

verus! {
pub(crate) open spec fn recorded(
    view: Projection, sites: Sites, kinds: Seq<NodeKind>, h: Seq<Diff>, i: int,
) -> bool {
    let p = parent(view, sites, i);
    let id = number(view, keys(sites), i);
    let index = h[i].at(p).0;
    &&& index == rank(view, sites, p, i)
    &&& !h[i].reusable(view.document, id, p, kinds[i]) ==>
        h.last().added().contains(Edit::InsertNode { id, parent: p, index, kind: kinds[i] })
}

// Each visit advances just its own parent's counter, including visits that
// keep an old child. Every earlier insertion is below that counter.
spec fn below(d: Diff) -> bool {
    forall|i: int| 0 <= i < d.added().len() ==> match #[trigger] d.added()[i] {
        Edit::InsertNode { parent, index, .. } => index < d.at(parent).0,
        _ => false,
    }
}

proof fn prefix(view: Projection, sites: Sites, kinds: Seq<NodeKind>, h: Seq<Diff>, n: int)
    requires history(view, sites, kinds, h, sites.len() as int), 0 <= n <= sites.len(),
    ensures below(h[n]), ascending(h[n].added()),
        forall|p| (#[trigger] h[n].at(p)).0 == rank(view, sites, p, n),
    decreases n,
{
    if n == 0 { return; }
    prefix(view, sites, kinds, h, n-1);
    assert(decision(view, sites, kinds, h, n-1));
    let a = h[n-1];
    let b = h[n];
    let xs = a.added();
    let ys = b.added();
    assert forall|p| (#[trigger] b.at(p)).0 == rank(view, sites, p, n) by {
        assert(a.at(p).0 == rank(view, sites, p, n-1));
    }
    assert forall|i: int| 0 <= i < ys.len() implies match #[trigger] ys[i] {
        Edit::InsertNode { parent, index, .. } => index < b.at(parent).0,
        _ => false,
    } by {
        if i < xs.len() {
            assert(ys[i] == xs[i]);
            if let Edit::InsertNode { parent, .. } = xs[i] {
                assert(a.at(parent).0 <= b.at(parent).0);
            }
        }
    }
    assert forall|i: int, j: int| 0 <= i < j < ys.len() implies
        #[trigger] earlier(ys[i], ys[j]) by {
        assert(ys[i] == xs[i]);
        if j < xs.len() {
            assert(earlier(xs[i], xs[j]));
        }
    }
}

proof fn persists(view: Projection, sites: Sites, kinds: Seq<NodeKind>, h: Seq<Diff>, n: int, e: Edit)
    requires history(view, sites, kinds, h, sites.len() as int), 0 <= n <= sites.len(),
        h[n].added().contains(e),
    ensures h.last().added().contains(e),
    decreases sites.len()-n,
{
    if n < sites.len() {
        assert(decision(view, sites, kinds, h, n));
        let i = h[n].added().index_of(e);
        assert(h[n+1].added()[i] == e);
        persists(view, sites, kinds, h, n+1, e);
    } else {
        assert(h[n] == h.last());
    }
}

pub(crate) proof fn generated(view: Projection, sites: Sites, kinds: Seq<NodeKind>, h: Seq<Diff>)
    requires history(view, sites, kinds, h, sites.len() as int),
    ensures ascending(h.last().added()),
        forall|i: int| 0 <= i < sites.len() ==> #[trigger] recorded(view, sites, kinds, h, i),
{
    prefix(view, sites, kinds, h, sites.len() as int);
    assert(h[sites.len() as int] == h.last());
    assert forall|i: int| 0 <= i < sites.len() implies
        #[trigger] recorded(view, sites, kinds, h, i) by {
        prefix(view, sites, kinds, h, i);
        let p = parent(view, sites, i);
        let id = number(view, keys(sites), i);
        if !h[i].reusable(view.document, id, p, kinds[i]) {
            assert(decision(view, sites, kinds, h, i));
            let e = Edit::InsertNode { id, parent: p, index: h[i].at(p).0, kind: kinds[i] };
            assert(h[i+1].added()[h[i].added().len() as int] == e);
            persists(view, sites, kinds, h, i+1, e);
        }
    }
}
}
