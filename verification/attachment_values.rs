use crate::attachment::attached;
use crate::element::ElementId;
use crate::run_map::{Runs, divided, owner};
use vstd::prelude::*;

verus! {
// The owning run and the local offset may change while the scalar ID stays fixed.
pub(crate) open spec fn retained(
    a: Runs, k: ElementId, b: Runs, q: ElementId, id: ElementId,
) -> bool {
    let i = id.character - k.character;
    let j = id.character - q.character;
    &&& owner(b, q, id)
    &&& 0 <= i < a[k].text@.len()
    &&& 0 <= j < b[q].text@.len()
    &&& a[k].text@[i] == b[q].text@[j]
    &&& a[k].timestamp == b[q].timestamp
    &&& a[k].deletions@ == b[q].deletions@
}

pub(crate) open spec fn preserves(a: Runs, b: Runs) -> bool {
    forall|k: ElementId, id: ElementId| #[trigger] owner(a, k, id) ==>
        exists|q: ElementId| #[trigger] retained(a, k, b, q, id)
}

pub(crate) proof fn split(a: Runs, b: Runs, key: ElementId, cut: ElementId)
    requires divided(a, b, key, cut),
    ensures preserves(a, b),
{
    assert forall|k: ElementId, id: ElementId| #[trigger] owner(a, k, id) implies
        exists|q: ElementId| #[trigger] retained(a, k, b, q, id) by {
        if k == key && id.character >= cut.character {
            assert(retained(a, k, b, cut, id));
        } else {
            assert(retained(a, k, b, k, id));
        }
    }
}

pub(crate) proof fn attach(
    a: Runs, roots: Seq<ElementId>, b: Runs, out: Seq<ElementId>,
    parent: Option<ElementId>, first: ElementId, time: u64, text: Seq<char>, pos: usize,
)
    requires attached(a, roots, b, out, parent, first, time, text, pos),
    ensures preserves(a, b),
{
    assert forall|k: ElementId, id: ElementId| #[trigger] owner(a, k, id) implies
        exists|q: ElementId| #[trigger] retained(a, k, b, q, id) by {
        assert(retained(a, k, b, k, id));
    }
}

pub(crate) proof fn compose(a: Runs, m: Runs, b: Runs)
    requires a == m || preserves(a, m), preserves(m, b),
    ensures preserves(a, b),
{
    if a != m {
        assert forall|k: ElementId, id: ElementId| #[trigger] owner(a, k, id) implies
            exists|q: ElementId| #[trigger] retained(a, k, b, q, id) by {
            let p = choose|p: ElementId| #[trigger] retained(a, k, m, p, id);
            assert(owner(m, p, id));
            let q = choose|q: ElementId| #[trigger] retained(m, p, b, q, id);
            assert(retained(a, k, b, q, id));
        }
    }
}
}
