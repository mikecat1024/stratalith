use super::OperationId;
use std::collections::BTreeMap;
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, std_specs::btree::{
    btree_map_wf, lemma_btree_map_get_ensures_if_obeys_cmp_concrete_eq,
}};

#[cfg(verus_keep_ghost)]
verus! {
pub(crate) type Parents = Map<OperationId, Option<OperationId>>;

// A placement may name a parent whose own placement has yet to arrive.
pub(crate) open spec fn ranked(m: Parents, d: spec_fn(OperationId) -> nat) -> bool {
    forall|x: OperationId| #[trigger] m.contains_key(x) && m[x].is_some()
        ==> d(m[x].unwrap()) < d(x)
}

pub(crate) open spec fn acyclic(m: Parents) -> bool {
    exists|d: spec_fn(OperationId) -> nat| #[trigger] ranked(m, d)
}

pub(crate) open spec fn reaches(
    m: Parents, from: OperationId, target: OperationId, n: nat,
) -> bool
    decreases n,
{
    from == target || (n > 0 && m.contains_key(from) && m[from].is_some()
        && reaches(m, m[from].unwrap(), target, (n-1) as nat))
}

pub(crate) open spec fn ancestor(m: Parents, from: OperationId, target: OperationId) -> bool {
    exists|n: nat| #[trigger] reaches(m, from, target, n)
}

proof fn step(m: Parents, from: OperationId, target: OperationId)
    ensures ancestor(m, from, target) == (from == target ||
        (m.contains_key(from) && m[from].is_some() && ancestor(m, m[from].unwrap(), target))),
{
    if from == target {
        assert(reaches(m, from, target, 0));
    } else if ancestor(m, from, target) {
        let n = choose|n: nat| #[trigger] reaches(m, from, target, n);
        assert(n > 0);
        assert(reaches(m, m[from].unwrap(), target, (n-1) as nat));
    } else if m.contains_key(from) && m[from].is_some() && ancestor(m, m[from].unwrap(), target) {
        let n = choose|n: nat| #[trigger] reaches(m, m[from].unwrap(), target, n);
        assert(reaches(m, from, target, n+1));
    }
}

pub(crate) proof fn placed(m: Parents, node: OperationId, parent: Option<OperationId>)
    requires acyclic(m), parent.is_some() ==> !ancestor(m, parent.unwrap(), node),
    ensures acyclic(m.insert(node, parent)),
{
    let d = choose|d: spec_fn(OperationId) -> nat| #[trigger] ranked(m, d);
    // Raise the entire moved subtree together to preserve its internal edges.
    let lift = match parent { Some(p) => d(p) + 1, None => 0nat };
    let next = |x: OperationId| if ancestor(m, x, node) { d(x) + lift } else { d(x) };
    let after = m.insert(node, parent);
    assert forall|x: OperationId| #[trigger] after.contains_key(x) && after[x].is_some()
        implies next(after[x].unwrap()) < next(x) by {
        step(m, x, node);
        if x != node {
            assert(m.contains_key(x));
            assert(d(m[x].unwrap()) < d(x));
        }
    }
    assert(ranked(after, next));
}

// Changing the edge out of node leaves every path up to node intact.
proof fn path(
    m: Parents, from: OperationId, node: OperationId, n: nat,
    parent: Option<OperationId>, d: spec_fn(OperationId) -> nat,
)
    requires reaches(m, from, node, n), ranked(m.insert(node, parent), d),
    ensures d(node) <= d(from),
    decreases n,
{
    if from != node {
        assert(m.insert(node, parent).contains_key(from));
        assert(d(m[from].unwrap()) < d(from));
        path(m, m[from].unwrap(), node, (n-1) as nat, parent, d);
    }
}

proof fn decision(m: Parents, node: OperationId, parent: Option<OperationId>)
    requires acyclic(m),
    ensures !acyclic(m.insert(node, parent)) ==
        (parent.is_some() && ancestor(m, parent.unwrap(), node)),
{
    if parent.is_some() && ancestor(m, parent.unwrap(), node) {
        let p = parent.unwrap();
        let n = choose|n: nat| #[trigger] reaches(m, p, node, n);
        let after = m.insert(node, parent);
        if acyclic(after) {
            let d = choose|d: spec_fn(OperationId) -> nat| #[trigger] ranked(after, d);
            path(m, p, node, n, parent, d);
            assert(after.contains_key(node));
            assert(d(p) < d(node));
        }
    } else {
        placed(m, node, parent);
    }
}
}

// A root has an explicit entry with no parent. An unplaced node has none.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires btree_map_wf(parents),
    ensures r.is_some() == parents@.contains_key(node),
        r.is_some() ==> r.unwrap() == parents@[node],
))]
pub(super) fn lookup(
    parents: &BTreeMap<OperationId, Option<OperationId>>,
    node: OperationId,
) -> Option<Option<OperationId>> {
    let entry = parents.get(&node);
    #[cfg(verus_keep_ghost)]
    proof! {
        crate::operation_order::order_laws();
        lemma_btree_map_get_ensures_if_obeys_cmp_concrete_eq(parents, &node, entry);
    }
    entry.copied()
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires btree_map_wf(parents), acyclic(parents@),
    ensures r == (parent.is_some() && ancestor(parents@, parent.unwrap(), node)),
        r == !acyclic(parents@.insert(node, parent)),
))]
pub(super) fn would_cycle(
    parents: &BTreeMap<OperationId, Option<OperationId>>,
    node: OperationId,
    parent: Option<OperationId>,
) -> bool {
    #[cfg(verus_keep_ghost)]
    proof! { decision(parents@, node, parent); }
    let Some(mut current) = parent else { return false };
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost d = choose|d: spec_fn(OperationId) -> nat| #[trigger] ranked(parents@, d);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            btree_map_wf(parents), ranked(parents@, d), parent.is_some(),
            !acyclic(parents@.insert(node, parent)) == ancestor(parents@, parent.unwrap(), node),
            ancestor(parents@, current, node) == ancestor(parents@, parent.unwrap(), node),
        decreases d(current),
    ))]
    loop {
        #[cfg(verus_keep_ghost)]
        proof! {
            step(parents@, current, node);
            crate::operation_order::pair(current, node);
        }
        if current == node {
            return true;
        }
        let Some(Some(next)) = lookup(parents, current) else { return false };
        current = next;
    }
}
