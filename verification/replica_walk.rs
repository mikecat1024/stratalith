use crate::attachment::forest;
use crate::element::ElementId;
use crate::replica_frontier as frontier;
use crate::run_map::Runs;
use vstd::prelude::*;

verus! {
type Keys = Seq<ElementId>;

// Roots and children are stored in ascending order. The stack processes
// each list from the end and exhausts a subtree before its next sibling.
pub(crate) open spec fn advance(m: Runs, stack: Keys) -> Keys {
    stack.drop_last() + m[stack.last()].children@
}

pub(crate) open spec fn walk(m: Runs, stack: Keys, fuel: nat) -> Keys
    decreases fuel,
{
    if stack.len() == 0 || fuel == 0 { seq![] }
    else { seq![stack.last()] + walk(m, advance(m, stack), (fuel-1) as nat) }
}

pub(crate) open spec fn keys(m: Runs, roots: Keys) -> Keys {
    walk(m, roots, m.dom().len())
}

pub(crate) open spec fn state(m: Runs, roots: Keys, n: int, stack: Keys) -> bool {
    let all = keys(m, roots);
    &&& 0 <= n <= all.len()
    &&& n <= m.dom().len()
    &&& all.take(n).no_duplicates()
    &&& frontier::frontier(m, roots, all.take(n).to_set(), stack)
    &&& all.skip(n) == walk(m, stack, (m.dom().len()-n) as nat)
}

pub(crate) proof fn start(m: Runs, roots: Keys)
    requires forest(m, roots),
    ensures state(m, roots, 0, roots),
{
    frontier::start(m, roots);
    assert(keys(m, roots).take(0) =~= seq![]);
    assert(keys(m, roots).skip(0) =~= keys(m, roots));
}

proof fn consume(all: Keys, n: int, k: ElementId, rest: Keys)
    requires 0 <= n <= all.len(), all.skip(n) == seq![k] + rest,
    ensures n < all.len(), all[n] == k, all.take(n+1) == all.take(n).push(k),
        all.skip(n+1) == rest,
{
    assert(all.skip(n).len() == 1 + rest.len());
    assert(all.skip(n).len() == all.len() - n);
    assert(n < all.len());
    assert(all.skip(n)[0] == k);
    assert(all[n] == k);
    all.lemma_take_succ_push(n);
    assert(all.skip(n+1) =~= all.skip(n).skip(1));
    assert(all.skip(n).skip(1) =~= rest);
}

pub(crate) proof fn step(m: Runs, roots: Keys, n: int, stack: Keys)
    requires forest(m, roots), state(m, roots, n, stack), stack.len() > 0,
    ensures n < m.dom().len(), n < keys(m, roots).len(), m.contains_key(stack.last()),
        keys(m, roots)[n] == stack.last(), state(m, roots, n+1, advance(m, stack)),
{
    let all = keys(m, roots);
    let seen = all.take(n);
    let k = stack.last();
    frontier::step(m, roots, seen.to_set(), stack);
    assert(!seen.contains(k));
    assert(seen.push(k).no_duplicates());
    seen.lemma_push_to_set_commute(k);
    assert(seen.push(k).to_set().subset_of(m.dom()));
    seen.push(k).unique_seq_to_set();
    vstd::set_lib::lemma_len_subset(seen.push(k).to_set(), m.dom());
    assert(n < m.dom().len());
    consume(all, n, k, walk(m, advance(m, stack), (m.dom().len()-n-1) as nat));
}

pub(crate) proof fn finish(m: Runs, roots: Keys, n: int)
    requires forest(m, roots), state(m, roots, n, seq![]),
    ensures n == keys(m, roots).len(), n == m.dom().len(),
        keys(m, roots).no_duplicates(), keys(m, roots).to_set() == m.dom(),
{
    let all = keys(m, roots);
    frontier::finish(m, roots, all.take(n).to_set());
    assert(all.skip(n).len() == 0);
    assert(all.take(n) =~= all);
    all.unique_seq_to_set();
}
}

verus! {
proof fn exhaust(m: Runs, roots: Keys, n: int, stack: Keys)
    requires forest(m, roots), state(m, roots, n, stack),
    ensures keys(m, roots).no_duplicates(), keys(m, roots).to_set() == m.dom(),
        keys(m, roots).len() == m.dom().len(),
    decreases m.dom().len() - n,
{
    if stack.len() == 0 {
        assert(stack =~= seq![]);
        finish(m, roots, n);
    } else {
        step(m, roots, n, stack);
        exhaust(m, roots, n+1, advance(m, stack));
    }
}

pub(crate) proof fn complete(m: Runs, roots: Keys)
    requires forest(m, roots),
    ensures keys(m, roots).no_duplicates(), keys(m, roots).to_set() == m.dom(),
        keys(m, roots).len() == m.dom().len(),
{
    start(m, roots);
    exhaust(m, roots, 0, roots);
}
}
