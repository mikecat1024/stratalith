use crate::attachment::{attached, forest, ids, live};
use crate::element::ElementId;
use crate::replica_walk::{advance, complete, finish, keys, start, state, step};
use crate::run_map::Runs;
use vstd::prelude::*;

verus! {
type Keys = Seq<ElementId>;

pub(crate) open spec fn parent(a: Runs, roots: Keys) -> Option<ElementId> {
    let all = keys(a, roots);
    if all.len() == 0 { None } else { Some(all.last()) }
}

// A pending sibling or child would require another visit after the final key.
proof fn last_step(a: Runs, roots: Keys, n: int, stack: Keys)
    requires forest(a, roots), state(a, roots, n, stack), n + 1 == keys(a, roots).len(),
    ensures stack.len() == 1, stack.last() == keys(a, roots).last(),
        a.contains_key(stack.last()), a[stack.last()].children@.len() == 0,
{
    if stack.len() == 0 {
        assert(stack =~= seq![]);
        finish(a, roots, n);
        assert(false);
    }
    step(a, roots, n, stack);
    let next = advance(a, stack);
    if next.len() > 0 {
        step(a, roots, n + 1, next);
        assert(false);
    }
}

proof fn descend(a: Runs, roots: Keys, n: int, stack: Keys)
    requires forest(a, roots), state(a, roots, n, stack), n < keys(a, roots).len(),
    ensures live(a, parent(a, roots)), ids(a, roots, parent(a, roots)).len() == 0,
    decreases keys(a, roots).len() - n,
{
    if n + 1 == keys(a, roots).len() {
        last_step(a, roots, n, stack);
    } else {
        if stack.len() == 0 {
            assert(stack =~= seq![]);
            finish(a, roots, n);
            assert(false);
        }
        step(a, roots, n, stack);
        descend(a, roots, n + 1, advance(a, stack));
    }
}

pub(crate) proof fn leaf(a: Runs, roots: Keys)
    requires forest(a, roots),
    ensures live(a, parent(a, roots)), ids(a, roots, parent(a, roots)).len() == 0,
{
    start(a, roots);
    if keys(a, roots).len() > 0 {
        descend(a, roots, 0, roots);
    } else if roots.len() > 0 {
        step(a, roots, 0, roots);
        assert(false);
    }
}

// Only the final key has a different child list. Until it is popped,
// both traversals visit the same key and schedule the same children.
proof fn follow(
    a: Runs, roots: Keys, b: Runs, out: Keys, first: ElementId, time: u64, text: Seq<char>,
    n: int, stack: Keys,
)
    requires forest(a, roots), forest(b, out),
        attached(a, roots, b, out, parent(a, roots), first, time, text, 0),
        state(a, roots, n, stack), state(b, out, n, stack),
        keys(a, roots).no_duplicates(), n < keys(a, roots).len(),
        keys(a, roots).take(n) == keys(b, out).take(n),
    ensures keys(b, out).take(keys(a, roots).len() as int) == keys(a, roots),
        state(b, out, keys(a, roots).len() as int, seq![first]),
    decreases keys(a, roots).len() - n,
{
    if stack.len() == 0 {
        assert(stack =~= seq![]);
        finish(a, roots, n);
        assert(false);
    }
    let old_keys = keys(a, roots);
    let new_keys = keys(b, out);
    let k = stack.last();
    step(a, roots, n, stack);
    step(b, out, n, stack);
    old_keys.lemma_take_succ_push(n);
    new_keys.lemma_take_succ_push(n);
    assert(old_keys.take(n + 1) == new_keys.take(n + 1));
    assert(live(a, Some(k)));
    assert(ids(b, out, Some(k)) == b[k].children@);
    if n + 1 == old_keys.len() {
        last_step(a, roots, n, stack);
        assert(Some(k) == parent(a, roots));
        assert(b[k].children@ =~= seq![first]);
        assert(advance(b, stack) =~= seq![first]);
        assert(old_keys.take(n + 1) =~= old_keys);
    } else {
        assert(old_keys[n] != old_keys[old_keys.len() - 1]);
        assert(Some(k) != parent(a, roots));
        assert(b[k].children@ == a[k].children@);
        assert(advance(a, stack) == advance(b, stack));
        follow(a, roots, b, out, first, time, text, n + 1, advance(a, stack));
    }
}

#[verifier::spinoff_prover]
pub(crate) proof fn prefix(
    a: Runs, roots: Keys, b: Runs, out: Keys, first: ElementId, time: u64, text: Seq<char>,
)
    requires forest(a, roots), forest(b, out),
        attached(a, roots, b, out, parent(a, roots), first, time, text, 0),
    ensures keys(b, out).take(keys(a, roots).len() as int) == keys(a, roots),
        state(b, out, keys(a, roots).len() as int, seq![first]),
{
    hide(forest);
    hide(state);
    hide(crate::run_map::layout);
    hide(crate::registration::complete);
    complete(a, roots);
    start(a, roots);
    start(b, out);
    assert(ids(b, out, None) == out);
    assert(keys(b, out).take(0) =~= seq![]);
    if keys(a, roots).len() == 0 {
        leaf(a, roots);
        assert(out =~= seq![first]);
        assert(keys(a, roots) =~= seq![]);
    } else {
        assert(roots == out);
        assert(keys(a, roots).take(0) =~= seq![]);
        follow(a, roots, b, out, first, time, text, 0, roots);
    }
}
}
