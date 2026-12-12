use crate::attachment::{attached, ids, live};
use crate::attachment_order::{ordered, sorted};
use crate::element::ElementId;
use crate::registration::{covered, piece};
use crate::run_map::{Runs, apart, owner};
use vstd::prelude::*;

verus! {
pub(crate) open spec fn edge(m: Runs, roots: Seq<ElementId>, p: Option<ElementId>, k: ElementId) -> bool {
    live(m, p) && ids(m, roots, p).contains(k)
}

pub(crate) open spec fn sole(m: Runs, roots: Seq<ElementId>, k: ElementId, p: Option<ElementId>) -> bool {
    edge(m, roots, p, k) && forall|q: Option<ElementId>| #[trigger] edge(m, roots, q, k) ==> q == p
}

pub(crate) open spec fn placed(m: Runs, roots: Seq<ElementId>) -> bool {
    forall|k: ElementId| #[trigger] m.contains_key(k) ==>
        exists|p: Option<ElementId>| #[trigger] sole(m, roots, k, p)
}

proof fn inserted(xs: Seq<ElementId>, pos: int, first: ElementId, k: ElementId)
    requires 0 <= pos <= xs.len(),
    ensures xs.insert(pos, first).contains(k) == (xs.contains(k) || k == first),
{
    let ys = xs.insert(pos, first);
    if ys.contains(k) {
        let i = choose|i: int| 0 <= i < ys.len() && ys[i] == k;
        if i < pos { assert(xs[i] == k); }
        if i > pos { assert(xs[i - 1] == k); }
    }
    if xs.contains(k) {
        let i = choose|i: int| 0 <= i < xs.len() && xs[i] == k;
        if i < pos { assert(ys[i] == k); } else { assert(ys[i + 1] == k); }
    }
    assert(ys[pos] == first);
}

spec fn previous(k: ElementId) -> ElementId {
    ElementId { character: (k.character - 1) as u32, ..k }
}

// Only the first new run is linked from an old list. Each later run is
// linked from the run containing the immediately preceding scalar.
proof fn classify(
    a: Runs, roots: Seq<ElementId>, b: Runs, out: Seq<ElementId>,
    parent: Option<ElementId>, first: ElementId, time: u64, text: Seq<char>, pos: usize,
    p: Option<ElementId>, k: ElementId,
)
    requires ordered(a, roots), attached(a, roots, b, out, parent, first, time, text, pos),
        b.contains_key(k),
    ensures edge(b, out, p, k) == if k.insertion != first.insertion {
        edge(a, roots, p, k)
    } else if k.character == 0 {
        p == parent
    } else {
        p.is_some() && owner(b, p.unwrap(), previous(k))
    },
{
    if live(a, p) {
        let xs = ids(a, roots, p);
        assert(sorted(a, xs));
        if xs.contains(k) {
            let i = choose|i: int| 0 <= i < xs.len() && xs[i] == k;
            assert(a.contains_key(xs[i]));
        }
        if p == parent {
            inserted(xs, pos as int, first, k);
        }
        assert(ids(b, out, p).contains(k) == (xs.contains(k) || (p == parent && k == first)));
    } else if live(b, p) {
        let q = p.unwrap();
        assert(q.insertion == first.insertion);
        assert(piece(q, b[q], text, time));
        let xs = b[q].children@;
        if xs.contains(k) {
            let i = choose|i: int| 0 <= i < xs.len() && xs[i] == k;
            assert(i == 0);
            assert(owner(b, q, previous(k)));
        }
        if k.insertion == first.insertion && k.character > 0 && owner(b, q, previous(k)) {
            assert(piece(k, b[k], text, time));
            assert(apart(q, b[q].len, k, b[k].len));
            assert(q.character + b[q].len == k.character);
            assert(xs[0] == k);
        }
    }
}

pub(crate) proof fn preserve(
    a: Runs, roots: Seq<ElementId>, b: Runs, out: Seq<ElementId>,
    parent: Option<ElementId>, first: ElementId, time: u64, text: Seq<char>, pos: usize,
)
    requires placed(a, roots), ordered(a, roots),
        attached(a, roots, b, out, parent, first, time, text, pos),
    ensures placed(b, out),
{
    assert forall|k: ElementId| #[trigger] b.contains_key(k) implies
        exists|p: Option<ElementId>| #[trigger] sole(b, out, k, p) by {
        let p = if k.insertion != first.insertion {
            assert(a.contains_key(k));
            choose|p: Option<ElementId>| #[trigger] sole(a, roots, k, p)
        } else if k.character == 0 {
            parent
        } else {
            assert(piece(k, b[k], text, time));
            assert(covered(b, previous(k)));
            let q = choose|q: ElementId| #[trigger] owner(b, q, previous(k));
            crate::run_map::unique_owner(b, q, previous(k));
            Some(q)
        };
        classify(a, roots, b, out, parent, first, time, text, pos, p, k);
        assert forall|q: Option<ElementId>| #[trigger] edge(b, out, q, k) implies q == p by {
            classify(a, roots, b, out, parent, first, time, text, pos, q, k);
        }
        assert(sole(b, out, k, p));
    }
}

pub(crate) proof fn split(a: Runs, b: Runs, roots: Seq<ElementId>, key: ElementId, cut: ElementId)
    requires crate::run_map::divided(a, b, key, cut), ordered(a, roots), placed(a, roots),
    ensures placed(b, roots),
{
    assert forall|k: ElementId| #[trigger] b.contains_key(k) implies
        exists|p: Option<ElementId>| #[trigger] sole(b, roots, k, p) by {
        let p = if k == cut {
            assert(b[key].children@[0] == cut);
            Some(key)
        } else {
            assert(a.contains_key(k));
            let old = choose|q: Option<ElementId>| #[trigger] sole(a, roots, k, q);
            let next = if old == Some(key) { Some(cut) } else { old };
            assert(ids(b, roots, next) == ids(a, roots, old));
            next
        };
        assert(edge(b, roots, p, k));
        assert forall|q: Option<ElementId>| #[trigger] edge(b, roots, q, k) implies q == p by {
            if q == Some(key) {
                let i = choose|i: int| 0 <= i < b[key].children@.len() && b[key].children@[i] == k;
                assert(i == 0 && k == cut);
            } else {
                let old = if q == Some(cut) { Some(key) } else { q };
                assert(edge(a, roots, old, k));
                if k == cut {
                    let xs = ids(a, roots, old);
                    assert(sorted(a, xs));
                    let i = choose|i: int| 0 <= i < xs.len() && xs[i] == cut;
                    assert(a.contains_key(xs[i]));
                }
            }
        }
        assert(sole(b, roots, k, p));
    }
}
}
