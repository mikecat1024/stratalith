use crate::attachment::forest;
use crate::attachment_order::{ordered, sorted, times};
use crate::attachment_parent::{edge, sole};
use crate::attachment_rank::ranked;
use crate::element::ElementId;
use crate::replica_walk::{advance, keys, walk};
use crate::run::Run;
use crate::run_map::{Runs, layout, owner};
use crate::sibling::earlier;
use crate::scalar_order::{full, same};
use vstd::{prelude::*, std_specs::btree::btree_set_wf};

verus! {
pub(crate) open spec fn same_structure(a: Runs, b: Runs) -> bool {
    &&& a.dom() == b.dom()
    &&& forall|k: ElementId| #[trigger] a.contains_key(k) ==> {
        &&& b[k] == (Run { deletions: b[k].deletions, ..a[k] })
        &&& btree_set_wf(&b[k].deletions)
    }
}

proof fn siblings(a: Runs, b: Runs, ids: Seq<ElementId>)
    requires same_structure(a, b), sorted(a, ids),
    ensures sorted(b, ids),
{
    assert forall|i: int, j: int| 0 <= i < j < ids.len() implies
        earlier((#[trigger] ids[i], times(b)(ids[i])), (#[trigger] ids[j], times(b)(ids[j]))) by {
        assert(a.contains_key(ids[i]) && a.contains_key(ids[j]));
    }
}

// Hidden runs still schedule their children, so marks cannot change the stack.
proof fn traversal(
    a: Runs, b: Runs, roots: Seq<ElementId>, stack: Seq<ElementId>, fuel: nat,
)
    requires same_structure(a, b), ordered(a, roots),
        forall|i: int| 0 <= i < stack.len() ==> a.contains_key(#[trigger] stack[i]),
    ensures walk(a, stack, fuel) == walk(b, stack, fuel),
    decreases fuel,
{
    if stack.len() > 0 && fuel > 0 {
        let k = stack.last();
        assert(a.contains_key(k));
        assert(sorted(a, a[k].children@));
        let next = advance(a, stack);
        assert(next == advance(b, stack));
        assert forall|i: int| 0 <= i < next.len() implies a.contains_key(#[trigger] next[i]) by {
            if i < stack.len() - 1 {
                assert(next[i] == stack[i]);
            } else {
                assert(next[i] == a[k].children@[i - (stack.len() - 1)]);
            }
        }
        traversal(a, b, roots, next, (fuel - 1) as nat);
    }
}

pub(crate) proof fn preserve(a: Runs, b: Runs, roots: Seq<ElementId>)
    requires forest(a, roots), same_structure(a, b),
    ensures forest(b, roots), keys(a, roots) == keys(b, roots), full(a, roots) == full(b, roots),
        forall|k: ElementId, id: ElementId| #![trigger owner(a, k, id)] #![trigger owner(b, k, id)]
            owner(a, k, id) == owner(b, k, id),
{
    assert(layout(b));
    siblings(a, b, roots);
    assert forall|k: ElementId| #[trigger] b.contains_key(k) implies sorted(b, b[k].children@) by {
        assert(a.contains_key(k));
        siblings(a, b, a[k].children@);
    }
    assert forall|k: ElementId| #[trigger] b.contains_key(k) implies
        exists|p: Option<ElementId>| #[trigger] sole(b, roots, k, p) by {
        assert(a.contains_key(k));
        let p = choose|p: Option<ElementId>| #[trigger] sole(a, roots, k, p);
        assert(edge(b, roots, p, k));
        assert forall|q: Option<ElementId>| #[trigger] edge(b, roots, q, k) implies q == p by {
            assert(edge(a, roots, q, k));
        }
        assert(sole(b, roots, k, p));
    }
    let rank = choose|rank: spec_fn(ElementId) -> nat| #[trigger] ranked(a, rank);
    assert forall|k: ElementId, i: int| b.contains_key(k) && 0 <= i < b[k].children@.len()
        implies rank(k) < rank(#[trigger] b[k].children@[i]) by {
        assert(a.contains_key(k));
        assert(rank(k) < rank(a[k].children@[i]));
    }
    assert(ranked(b, rank));
    traversal(a, b, roots, roots, a.dom().len());
    crate::replica_walk::complete(a, roots);
    let all = keys(a, roots);
    assert forall|i: int| 0 <= i < all.len() implies a[#[trigger] all[i]].len == b[all[i]].len by {
        assert(all.to_set().contains(all[i]));
        assert(a.contains_key(all[i]));
    }
    same(a, b, all);
}
}
