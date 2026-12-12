use crate::attachment::forest;
use crate::attachment_values::{preserves, retained};
use crate::deletion::marked;
use crate::element::{self, ElementId, ElementSpan, OperationId};
use crate::mark_bounds::{aligned, within};
use crate::mark_frame::{preserve, same_structure};
use crate::registration::covered;
use crate::reindex::current;
use crate::replica_walk::keys;
use crate::run_map::{Runs, layout, owner, unique_owner};
use crate::undo::UndoneGroups;
use crate::scalar_order::full;
use vstd::{prelude::*, std_specs::btree::btree_set_wf};

verus! {
type Groups = UndoneGroups<OperationId, (u64, OperationId)>;

// Boundary with BTreeMap::range_mut. Each visited run has the postcondition
// of the production mark function. Entries outside the range are untouched.
pub(crate) open spec fn range_update(
    m: Runs, b: Runs, first: ElementId, last: ElementId, op: OperationId,
) -> bool {
    &&& b.dom() == m.dom()
    &&& forall|k: ElementId| #[trigger] m.contains_key(k) ==>
        if within(k, first, last) { marked(m[k], b[k], op) } else { m[k] == b[k] }
}

pub(crate) open spec fn effect(
    a: Runs, b: Runs, ids: Seq<ElementId>, op: OperationId,
) -> bool {
    &&& layout(a) && layout(b)
    &&& forall|id: ElementId| #![trigger covered(a, id)] #![trigger covered(b, id)]
        covered(a, id) == covered(b, id)
    &&& forall|k: ElementId, q: ElementId, id: ElementId|
        #[trigger] owner(a, k, id) && #[trigger] owner(b, q, id) ==> {
        &&& a[k].text@[id.character - k.character] == b[q].text@[id.character - q.character]
        &&& a[k].timestamp == b[q].timestamp
        &&& b[q].deletions@ == if ids.contains(id) { a[k].deletions@.insert(op) } else { a[k].deletions@ }
    }
}

proof fn frame(m: Runs, b: Runs, first: ElementId, last: ElementId, op: OperationId)
    requires layout(m), range_update(m, b, first, last, op),
    ensures same_structure(m, b),
{
    assert forall|k: ElementId| #[trigger] m.contains_key(k) implies {
        &&& b[k] == (crate::run::Run { deletions: b[k].deletions, ..m[k] })
        &&& btree_set_wf(&b[k].deletions)
    } by {
        assert(crate::run::valid(k, m[k]));
    }
}

// Compose the split postconditions and the pointwise result of marking.
pub(crate) proof fn span(
    a: Runs, m: Runs, b: Runs, roots: Seq<ElementId>, span: ElementSpan,
    last: ElementId, op: OperationId,
)
    requires forest(a, roots), forest(m, roots), aligned(m, span, last), preserves(a, m),
        forall|id: ElementId| #![trigger covered(a, id)] #![trigger covered(m, id)]
            covered(a, id) == covered(m, id),
        range_update(m, b, span.first, last, op),
    ensures forest(b, roots), keys(b, roots) == keys(m, roots), effect(a, b, element::ids(span), op),
        full(m, roots) == full(b, roots),
{
    frame(m, b, span.first, last, op);
    preserve(m, b, roots);
    assert forall|id: ElementId| #![trigger covered(a, id)] #![trigger covered(b, id)]
        covered(a, id) == covered(b, id) by {
        if covered(m, id) {
            let q = choose|q: ElementId| #[trigger] owner(m, q, id);
            assert(owner(b, q, id));
        }
        if covered(b, id) {
            let q = choose|q: ElementId| #[trigger] owner(b, q, id);
            assert(owner(m, q, id));
        }
    }
    assert forall|k: ElementId, q: ElementId, id: ElementId|
        #[trigger] owner(a, k, id) && #[trigger] owner(b, q, id) implies {
        &&& a[k].text@[id.character - k.character] == b[q].text@[id.character - q.character]
        &&& a[k].timestamp == b[q].timestamp
        &&& b[q].deletions@ == if element::ids(span).contains(id) { a[k].deletions@.insert(op) } else { a[k].deletions@ }
    } by {
        let p = choose|p: ElementId| #[trigger] retained(a, k, m, p, id);
        assert(owner(m, q, id));
        unique_owner(m, q, id);
        assert(q == p);
        assert(within(q, span.first, last) == element::ids(span).contains(id));
    }
}

pub(crate) proof fn visibility(
    a: Runs, b: Runs, ids: Seq<ElementId>, op: OperationId, groups: &Groups,
    k: ElementId, q: ElementId, id: ElementId,
)
    requires layout(a), layout(b), effect(a, b, ids, op), owner(a, k, id), owner(b, q, id),
    ensures current(b, groups)(q) == (current(a, groups)(k) && (!ids.contains(id) || groups.inactive(op))),
{
    assert(crate::run::valid(k, a[k]));
    assert(crate::run::valid(q, b[q]));
    assert(a[k].first.insertion == b[q].first.insertion);
    if current(b, groups)(q) {
        if ids.contains(id) { assert(b[q].deletions@.contains(op)); }
        assert forall|d: OperationId| #[trigger] a[k].deletions@.contains(d) implies groups.inactive(d) by {
            assert(b[q].deletions@.contains(d));
        }
        assert(current(a, groups)(k));
    }
    if current(a, groups)(k) && (!ids.contains(id) || groups.inactive(op)) {
        assert forall|d: OperationId| #[trigger] b[q].deletions@.contains(d) implies groups.inactive(d) by {
            if d != op || !ids.contains(id) { assert(a[k].deletions@.contains(d)); }
        }
        assert(current(b, groups)(q));
    }
}
}

verus! {
// Multiple spans can overlap or be delivered twice. An operation ID is
// present once on exactly the union of the targeted scalars and prior marks.
pub(crate) proof fn compose(
    a: Runs, m: Runs, b: Runs, left: Seq<ElementId>, right: Seq<ElementId>, op: OperationId,
)
    requires effect(a, m, left, op), effect(m, b, right, op),
    ensures effect(a, b, left + right, op),
{
    assert forall|id: ElementId| #![trigger covered(a, id)] #![trigger covered(b, id)]
        covered(a, id) == covered(b, id) by {
        assert(covered(m, id) == covered(a, id));
    }
    assert forall|k: ElementId, q: ElementId, id: ElementId|
        #[trigger] owner(a, k, id) && #[trigger] owner(b, q, id) implies {
        &&& a[k].text@[id.character - k.character] == b[q].text@[id.character - q.character]
        &&& a[k].timestamp == b[q].timestamp
        &&& b[q].deletions@ == if (left + right).contains(id) { a[k].deletions@.insert(op) } else { a[k].deletions@ }
    } by {
        assert(covered(a, id));
        assert(covered(m, id));
        let p = choose|p: ElementId| #[trigger] owner(m, p, id);
        vstd::seq_lib::lemma_seq_concat_contains_all_elements(left, right, id);
        assert((left + right).contains(id) == (left.contains(id) || right.contains(id)));
        assert(a[k].deletions@.insert(op).insert(op) =~= a[k].deletions@.insert(op));
    }
}

pub(crate) proof fn sequence(states: Seq<Runs>, spans: Seq<ElementSpan>, op: OperationId)
    requires states.len() == spans.len() + 1, layout(states[0]),
        forall|i: int| 0 <= i < spans.len() ==> effect(states[i], states[i+1], element::ids(#[trigger] spans[i]), op),
    ensures effect(states[0], states.last(), element::expand(spans), op),
    decreases spans.len(),
{
    if spans.len() == 0 {
        let m = states[0];
        assert(states.last() == m);
        assert forall|k: ElementId, q: ElementId, id: ElementId|
            #[trigger] owner(m, k, id) && #[trigger] owner(m, q, id) implies k == q by {
            unique_owner(m, k, id);
        }
        assert(effect(m, m, seq![], op));
    } else {
        let n = spans.len()-1;
        assert forall|i: int| 0 <= i < n implies effect(states.drop_last()[i], states.drop_last()[i+1],
            element::ids(#[trigger] spans.drop_last()[i]), op) by {
            assert(spans.drop_last()[i] == spans[i]);
        }
        sequence(states.drop_last(), spans.drop_last(), op);
        assert(states.drop_last().last() == states[n]);
        assert(effect(states[n], states.last(), element::ids(spans[n]), op));
        compose(states[0], states[n], states.last(), element::expand(spans.drop_last()), element::ids(spans[n]), op);
    }
}
}
