use crate::{
    Document, Edit, NodeMap, cut_coverage::closed, cuts::removals, mutation::changed,
    offset::inserted, projection_trace::{consistent, effect}, relocate::siblings,
    remap::Change, reservations::plan, structural_batch::{outcome, trace},
    trace::single_replace, tree::Staged, write_trace::State,
};
use vstd::prelude::*;

verus! {
pub(crate) open spec fn earlier(e: Edit, f: Edit) -> bool {
    match (e, f) {
        (Edit::InsertNode { parent: p, index: i, .. },
         Edit::InsertNode { parent: q, index: j, .. }) => p != q || i < j,
        _ => false,
    }
}

pub(crate) open spec fn ascending(add: Seq<Edit>) -> bool {
    forall|i: int, j: int| 0 <= i < j < add.len() ==> #[trigger] earlier(add[i], add[j])
}

pub(crate) open spec fn at(doc: Document, e: Edit) -> bool {
    match e {
        Edit::InsertNode { id, parent, index, .. } => {
            let xs = siblings(doc.arena.nodes@, doc.blocks@, parent);
            index < xs.len() && xs[index as int] == id
        },
        _ => false,
    }
}

pub(crate) open spec fn positioned(b: State, e: Edit) -> bool {
    at(b.0, e)
}

// The new insertion changes only one sibling list. Its prefix up to the
// insertion point includes every earlier insertion into that list.
proof fn step(a: Staged, b: Staged, e: Edit, prior: Edit)
    requires changed(a, b, e), e is InsertNode,
        prior == e || (earlier(prior, e) && at(a.document, prior)),
    ensures at(b.document, prior),
{
    let m = a.document.arena.nodes@;
    let n = b.document.arena.nodes@;
    if let Edit::InsertNode { id, parent, index, kind } = e {
        assert(inserted(a.document, b.document, id, parent, index, kind));
        let before = siblings(m, a.document.blocks@, parent);
        let after = siblings(n, b.document.blocks@, parent);
        assert(index <= before.len());
        assert(after == before.insert(index as int, id));
        if prior == e {
            assert(after[index as int] == id);
        } else if let Edit::InsertNode { parent: p, index: i, .. } = prior {
            if p == parent {
                assert(i < index);
                assert(after[i as int] == before[i as int]);
            } else {
                if let Some(x) = p {
                    assert(m.contains_key(x.0));
                    assert(n[x.0] == m[x.0]);
                }
                assert(siblings(n, b.document.blocks@, p) == siblings(m, a.document.blocks@, p));
            }
        }
    }
}

proof fn prefix(
    a: Document, b: Document, cut: Seq<Edit>, add: Seq<Edit>, cs: Seq<Change>,
    ss: Seq<Staged>, n: int,
)
    requires
        trace(a, cut+add, ss, Some((b, cs))), 0 <= n <= add.len(), ascending(add),
        forall|i: int| 0 <= i < add.len() ==> (#[trigger] add[i] is InsertNode),
    ensures forall|i: int| 0 <= i < n ==> at(ss[cut.len()+n].document, #[trigger] add[i]),
    decreases n,
{
    if n > 0 {
        prefix(a, b, cut, add, cs, ss, n-1);
        let k = cut.len()+n-1;
        assert((cut+add)[k] == add[n-1]);
        assert(changed(ss[k], ss[k+1], add[n-1]));
        assert forall|i: int| 0 <= i < n implies at(ss[k+1].document, #[trigger] add[i]) by {
            if i < n-1 {
                assert(earlier(add[i], add[n-1]));
                assert(at(ss[k].document, add[i]));
            }
            step(ss[k], ss[k+1], add[n-1], add[i]);
        }
    }
}

pub(crate) proof fn positions(
    a: State, b: State, ids: NodeMap, cut: Seq<Edit>, add: Seq<Edit>, keep: Map<u64, ()>,
    cs: Seq<Change>,
)
    requires
        consistent(a), consistent(b), closed(a.0, keep), removals(a.0, keep, cut),
        forall|i: int| 0 <= i < add.len() ==> (#[trigger] add[i] is InsertNode),
        effect(a, b, cut+add, ids.keys(), Ok(cs)), ascending(add),
    ensures forall|i: int| 0 <= i < add.len() ==> positioned(b, #[trigger] add[i]),
{
    if add.len() == 0 { return; }
    let xs = cut+add;
    if cut.len() > 0 {
        assert(xs[0] == cut[0]);
        assert(cut[0] is RemoveNode);
    } else {
        assert(xs[0] == add[0]);
        assert(add[0] is InsertNode);
    }
    assert(!single_replace(xs));
    assert(plan(a.0.arena.next_id, a.1, ids.keys(), xs, xs.len() as int).is_ok());
    assert(outcome(a.0, xs, Some((b.0, cs))));
    let ss = choose|ss: Seq<Staged>| #[trigger] trace(a.0, xs, ss, Some((b.0, cs)));
    prefix(a.0, b.0, cut, add, cs, ss, add.len() as int);
    assert(ss[xs.len() as int].document == b.0);
}
}
