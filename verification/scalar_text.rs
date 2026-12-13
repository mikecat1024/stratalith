use crate::attachment::forest;
use crate::element::{ElementId, OperationId};
use crate::mark_effect::effect;
use crate::registration::covered;
use crate::reindex::current;
use crate::replica_population::{population, size};
use crate::run_map::{Runs, layout, owner, unique_owner};
use crate::scalar_index::{exact, visible};
use crate::undo::UndoneGroups;
use vstd::prelude::*;

verus! {
type Groups = UndoneGroups<OperationId, (u64, OperationId)>;

pub(crate) open spec fn scalar(m: Runs, id: ElementId) -> char {
    let k = choose|k: ElementId| #[trigger] owner(m, k, id);
    m[k].text@[id.character - k.character]
}

pub(crate) open spec fn text(m: Runs, roots: Seq<ElementId>, groups: &Groups) -> Seq<char> {
    let xs = visible(m, roots, groups);
    Seq::new(xs.len(), |pos: int| scalar(m, xs[pos]))
}

pub(crate) proof fn value(m: Runs, k: ElementId, id: ElementId)
    requires layout(m), owner(m, k, id),
    ensures scalar(m, id) == m[k].text@[id.character - k.character],
{
    unique_owner(m, k, id);
    let q = choose|q: ElementId| #[trigger] owner(m, q, id);
    assert(q == k);
}

// A split may move a surviving scalar to a different run.
proof fn retained(a: Runs, b: Runs, ids: Seq<ElementId>, op: OperationId, id: ElementId)
    requires effect(a, b, ids, op), covered(b, id),
    ensures scalar(a, id) == scalar(b, id),
{
    assert(covered(a, id));
    let k = choose|k: ElementId| #[trigger] owner(a, k, id);
    let q = choose|q: ElementId| #[trigger] owner(b, q, id);
    value(a, k, id);
    value(b, q, id);
}

pub(crate) proof fn deletion(
    a: Runs, b: Runs, roots: Seq<ElementId>, groups: &Groups,
    ids: Seq<ElementId>, op: OperationId, start: int, end: int,
)
    requires forest(a, roots), forest(b, roots), effect(a, b, ids, op),
        0 <= start <= end <= visible(a, roots, groups).len(),
        visible(b, roots, groups) == if groups.inactive(op) {
            visible(a, roots, groups)
        } else {
            visible(a, roots, groups).take(start) + visible(a, roots, groups).skip(end)
        },
    ensures text(b, roots, groups) == if groups.inactive(op) {
        text(a, roots, groups)
    } else {
        text(a, roots, groups).take(start) + text(a, roots, groups).skip(end)
    },
{
    exact(b, roots, groups);
    size(b, roots, groups);
    let xs = visible(a, roots, groups);
    let ys = visible(b, roots, groups);
    let before = text(a, roots, groups);
    let after = text(b, roots, groups);
    let expected = if groups.inactive(op) { before } else { before.take(start) + before.skip(end) };
    assert forall|i: int| 0 <= i < after.len() implies #[trigger] after[i] == expected[i] by {
        let id = ys[i];
        assert(population(b, groups).contains(id));
        let k = choose|k: ElementId| #[trigger] owner(b, k, id) && current(b, groups)(k);
        assert(covered(b, id));
        retained(a, b, ids, op, id);
        let j = if groups.inactive(op) || i < start { i } else { i - start + end };
        assert(id == xs[j]);
        assert(expected[i] == before[j]);
    }
    assert(after =~= expected);
}
}
