use crate::attachment::{self, forest};
use crate::element::ElementId;
use crate::replica_walk::{advance, finish, keys, start, state, step};
use crate::run_map::{Runs, divided};
use crate::scalar_order::{chunk, flatten, full};
use vstd::prelude::*;

verus! {
proof fn partition(a: Runs, b: Runs, key: ElementId, cut: ElementId)
    requires divided(a, b, key, cut),
    ensures chunk(key, a[key].len) == chunk(key, b[key].len) + chunk(cut, b[cut].len),
{
    assert(crate::run::valid(key, a[key]));
    let left = chunk(key, b[key].len);
    let right = chunk(cut, b[cut].len);
    let original = chunk(key, a[key].len);
    assert forall|i: int| 0 <= i < original.len() implies
        #[trigger] original[i] == (left + right)[i] by {
        if i < left.len() {
            assert(original[i] == left[i]);
        } else {
            assert(key.character + i == cut.character + (i - left.len()));
            assert(original[i] == right[i - left.len()]);
        }
    }
    assert(original =~= left + right);
}

spec fn prefix(m: Runs, roots: Seq<ElementId>, n: int) -> Seq<ElementId> {
    flatten(m, keys(m, roots).take(n))
}

proof fn visit(m: Runs, roots: Seq<ElementId>, n: int, stack: Seq<ElementId>)
    requires forest(m, roots), state(m, roots, n, stack), stack.len() > 0,
    ensures m.contains_key(stack.last()), state(m, roots, n + 1, advance(m, stack)),
        prefix(m, roots, n + 1) == prefix(m, roots, n) + chunk(stack.last(), m[stack.last()].len),
{
    step(m, roots, n, stack);
    let all = keys(m, roots);
    assert(all.take(n + 1).last() == stack.last());
    assert(all.take(n + 1).drop_last() =~= all.take(n));
}

// Both traversals have emitted the same scalars and face the same stack.
// At the split, visiting the right half restores the original pending children.
proof fn follow(
    a: Runs, b: Runs, roots: Seq<ElementId>, key: ElementId, cut: ElementId,
    stack: Seq<ElementId>, i: int, j: int,
)
    requires forest(a, roots), forest(b, roots), divided(a, b, key, cut),
        state(a, roots, i, stack), state(b, roots, j, stack),
        prefix(a, roots, i) == prefix(b, roots, j),
    ensures full(a, roots) == full(b, roots),
    decreases a.dom().len() - i,
{
    if stack.len() == 0 {
        assert(stack =~= seq![]);
        finish(a, roots, i);
        finish(b, roots, j);
        assert(keys(a, roots).take(i) =~= keys(a, roots));
        assert(keys(b, roots).take(j) =~= keys(b, roots));
    } else {
        let k = stack.last();
        let next = advance(a, stack);
        let pending = advance(b, stack);
        visit(a, roots, i, stack);
        visit(b, roots, j, stack);
        if k == key {
            assert(pending =~= stack.drop_last().push(cut));
            assert(pending.last() == cut);
            visit(b, roots, j + 1, pending);
            assert(pending.drop_last() =~= stack.drop_last());
            assert(advance(b, pending) == next);
            partition(a, b, key, cut);
            assert(prefix(a, roots, i + 1) =~= prefix(b, roots, j + 2));
            follow(a, b, roots, key, cut, next, i + 1, j + 2);
        } else {
            assert(k != cut);
            assert(a[k] == b[k]);
            assert(pending == next);
            follow(a, b, roots, key, cut, next, i + 1, j + 1);
        }
    }
}

pub(crate) proof fn split(a: Runs, b: Runs, roots: Seq<ElementId>, key: ElementId, cut: ElementId)
    requires forest(a, roots), divided(a, b, key, cut),
    ensures full(a, roots) == full(b, roots),
{
    attachment::split(a, b, roots, key, cut);
    start(a, roots);
    start(b, roots);
    assert(prefix(a, roots, 0) =~= seq![]);
    assert(prefix(b, roots, 0) =~= seq![]);
    follow(a, b, roots, key, cut, roots, 0, 0);
}
}
