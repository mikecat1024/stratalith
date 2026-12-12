use crate::element::ElementId;
use crate::run_map::Runs;
use crate::sibling::earlier;
use crate::sibling_order::{Times, arranged};
use vstd::prelude::*;

verus! {
pub(crate) open spec fn times(m: Runs) -> Times {
    |id: ElementId| m[id].timestamp
}

pub(crate) open spec fn sorted(m: Runs, ids: Seq<ElementId>) -> bool {
    &&& arranged(ids, times(m))
    &&& forall|i: int| 0 <= i < ids.len() ==> m.contains_key(#[trigger] ids[i])
}

pub(crate) open spec fn ordered(m: Runs, roots: Seq<ElementId>) -> bool {
    &&& sorted(m, roots)
    &&& forall|k: ElementId| #[trigger] m.contains_key(k) ==> sorted(m, m[k].children@)
}

// Updating a parent's children does not affect its rank among its own siblings.
proof fn retained(a: Runs, b: Runs, ids: Seq<ElementId>)
    requires sorted(a, ids),
        forall|k: ElementId| #[trigger] a.contains_key(k) ==>
            b.contains_key(k) && b[k].timestamp == a[k].timestamp,
    ensures sorted(b, ids),
{
    assert forall|i: int, j: int| 0 <= i < j < ids.len() implies
        earlier((#[trigger] ids[i], times(b)(ids[i])), (#[trigger] ids[j], times(b)(ids[j]))) by {
        assert(a.contains_key(ids[i]) && a.contains_key(ids[j]));
    }
}
}

use crate::attachment::{attached, ids, live};
use crate::registration::piece;
use crate::sibling_order::linked;

verus! {
pub(crate) proof fn preserve(
    a: Runs, roots: Seq<ElementId>, b: Runs, out: Seq<ElementId>,
    parent: Option<ElementId>, first: ElementId, time: u64, text: Seq<char>, pos: usize,
)
    requires ordered(a, roots), attached(a, roots, b, out, parent, first, time, text, pos),
    ensures ordered(b, out),
{
    let before = ids(a, roots, parent);
    let after = ids(b, out, parent);
    assert(sorted(a, before));
    retained(a, b, before);
    assert(!a.contains_key(first));
    if before.contains(first) {
        let i = choose|i: int| 0 <= i < before.len() && before[i] == first;
        assert(a.contains_key(before[i]));
    }
    assert(b.contains_key(first));
    assert(piece(first, b[first], text, time));
    assert forall|i: int| 0 <= i < before.len() implies
        (i < pos) == earlier((#[trigger] before[i], times(b)(before[i])), (first, time)) by {
        assert(a.contains_key(before[i]));
    }
    linked(before, (first, time), times(b), pos);
    assert(after == before.insert(pos as int, first));
    assert forall|i: int| 0 <= i < after.len() implies b.contains_key(#[trigger] after[i]) by {
        if i < pos { assert(after[i] == before[i]); }
        if i > pos { assert(after[i] == before[i-1]); }
    }
    assert(sorted(b, after));

    // Each old list is either the insertion site or has identical ranks.
    assert forall|p: Option<ElementId>| live(a, p) implies sorted(b, #[trigger] ids(b, out, p)) by {
        if p != parent {
            assert(sorted(a, ids(a, roots, p)));
            retained(a, b, ids(a, roots, p));
        }
    }
    assert(sorted(b, ids(b, out, None)));
    assert forall|k: ElementId| #[trigger] b.contains_key(k) implies sorted(b, b[k].children@) by {
        if k.insertion == first.insertion {
            // A new chunk has at most one child, the next registered chunk.
            assert(piece(k, b[k], text, time));
            assert(b[k].children@.len() <= 1);
        } else {
            assert(a.contains_key(k));
            assert(sorted(b, ids(b, out, Some(k))));
        }
    }
}

pub(crate) proof fn split(
    a: Runs, b: Runs, roots: Seq<ElementId>, key: ElementId, cut: ElementId,
)
    requires crate::run_map::divided(a, b, key, cut), ordered(a, roots),
    ensures ordered(b, roots),
{
    assert forall|k: ElementId| #[trigger] a.contains_key(k) implies
        b.contains_key(k) && b[k].timestamp == a[k].timestamp by {
        if k != key {
            assert(k != cut);
            assert(b[k] == a[k]);
        }
    }
    retained(a, b, roots);
    assert forall|k: ElementId| #[trigger] b.contains_key(k) implies sorted(b, b[k].children@) by {
        if k == key {
            assert(b[k].children@ == seq![cut]);
        } else {
            let source = if k == cut { key } else { k };
            assert(a.contains_key(source));
            assert(b[k].children@ == a[source].children@);
            retained(a, b, a[source].children@);
        }
    }
}
}
