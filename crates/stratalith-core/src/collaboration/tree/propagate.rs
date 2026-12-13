use super::{ApplyError, OperationId, TextReplica};
#[cfg(verus_keep_ghost)]
use crate::{ApplyOutcome, text_replica::outcome, undo_live::ready};
use std::collections::{BTreeMap, BTreeSet};
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, std_specs::btree::*, std_specs::iter::IteratorSpec};

#[cfg(verus_keep_ghost)]
verus! {
broadcast use vstd::std_specs::btree::lemma_btree_map_get_mut_ensures_if_obeys_cmp_concrete_eq;

pub(crate) open spec fn propagated(
    a: Map<OperationId, TextReplica>, b: Map<OperationId, TextReplica>,
    affected: Set<OperationId>, id: OperationId, targets: Seq<OperationId>, undone: bool,
) -> bool {
    &&& b.dom() == a.dom()
    &&& forall|node: OperationId| a.contains_key(node) && !affected.contains(node)
        ==> #[trigger] b[node] == a[node]
    &&& forall|node: OperationId| #[trigger] affected.contains(node) ==> {
        &&& a.contains_key(node)
        &&& b[node].ready()
        &&& ready(&b[node].history, &b[node].state)
        &&& outcome(&a[node], &b[node], id, id.sequence, targets, undone, Ok(ApplyOutcome::Applied))
    }
}

proof fn next(nodes: Seq<&OperationId>, n: int)
    requires nodes.no_duplicates(), 0 <= n < nodes.len(),
    ensures
        nodes.unref().to_set().contains(*nodes[n]),
        !nodes.unref().take(n).to_set().contains(*nodes[n]),
        nodes.unref().take(n+1).to_set() == nodes.unref().take(n).to_set().insert(*nodes[n]),
{
    let prefix = nodes.unref().take(n);
    nodes.unref().to_set_ensures();
    assert(nodes.unref()[n] == *nodes[n]);
    assert(nodes.unref().contains(*nodes[n]));
    prefix.to_set_ensures();
    if prefix.contains(*nodes[n]) {
        let k = choose|k: int| 0 <= k < n && prefix[k] == *nodes[n];
        assert(*nodes[k] == *nodes[n]);
    }
    assert(nodes.unref().take(n+1) =~= prefix.push(*nodes[n]));
    prefix.lemma_push_to_set_commute(*nodes[n]);
}

proof fn advance(
    a: Map<OperationId, TextReplica>, b: Map<OperationId, TextReplica>,
    c: Map<OperationId, TextReplica>, done: Set<OperationId>, node: OperationId,
    id: OperationId, targets: Seq<OperationId>, undone: bool,
)
    requires
        propagated(a, b, done, id, targets, undone),
        a.contains_key(node), !done.contains(node), c == b.insert(node, c[node]),
        c[node].ready(), ready(&c[node].history, &c[node].state),
        outcome(&a[node], &c[node], id, id.sequence, targets, undone, Ok(ApplyOutcome::Applied)),
    ensures propagated(a, c, done.insert(node), id, targets, undone),
{
    assert(c.dom() =~= a.dom());
    assert forall|k: OperationId| #[trigger] done.insert(node).contains(k) implies {
        &&& a.contains_key(k)
        &&& c[k].ready()
        &&& ready(&c[k].history, &c[k].state)
        &&& outcome(&a[k], &c[k], id, id.sequence, targets, undone, Ok(ApplyOutcome::Applied))
    } by {
        if k != node {
            assert(done.contains(k));
            assert(c[k] == b[k]);
        }
    }
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        btree_map_wf(old(texts)), btree_set_wf(affected),
        forall|node: OperationId| #[trigger] affected@.contains(node) ==> {
            &&& old(texts)@.contains_key(node)
            &&& ready(&old(texts)@[node].history, &old(texts)@[node].state)
            &&& !old(texts)@[node].history.index().contains_key(id)
        },
    ensures
        r == Ok(()), btree_map_wf(final(texts)),
        propagated(old(texts)@, final(texts)@, affected@, id, targets@, undone),
))]
pub(super) fn send(
    texts: &mut BTreeMap<OperationId, TextReplica>,
    affected: &BTreeSet<OperationId>,
    id: OperationId,
    targets: &[OperationId],
    undone: bool,
) -> Result<(), ApplyError> {
    #[cfg(verus_keep_ghost)]
    proof! { crate::operation_order::order_laws(); }
    let mut iter = affected.iter();
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost nodes = iter.remaining();
        let ghost mut n = 0int;
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= n <= nodes.len(), iter.remaining() == nodes.skip(n),
            nodes.no_duplicates(), nodes.unref().to_set() == affected@,
            btree_map_wf(texts),
            forall|node: OperationId| #[trigger] affected@.contains(node) ==> {
                &&& old(texts)@.contains_key(node)
                &&& ready(&old(texts)@[node].history, &old(texts)@[node].state)
                &&& !old(texts)@[node].history.index().contains_key(id)
            },
            propagated(old(texts)@, texts@, nodes.unref().take(n).to_set(), id, targets@, undone),
        decreases nodes.len() - n,
    ))]
    loop {
        let Some(node) = iter.next() else {
            #[cfg(verus_keep_ghost)]
            proof! { assert(nodes.unref().take(n) =~= nodes.unref()); }
            return Ok(());
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            crate::operation_order::order_laws();
            assert(node == nodes[n]);
            next(nodes, n);
            assert(texts@[*node] == old(texts)@[*node]);
        }
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost prior = texts@; }
        let text = texts.get_mut(node).expect("target text operation was applied");
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost before = *text; }
        #[cfg(verus_keep_ghost)]
        proof! { crate::text_replica::validity(text); }
        let result = text.set_undone(id, id.sequence, targets, undone);
        #[cfg(verus_keep_ghost)]
        proof! { crate::text_replica::expose(&before, text, id, id.sequence, targets@, undone, result); }
        result?;
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(iter.remaining() =~= nodes.skip(n+1));
            advance(old(texts)@, prior, texts@, nodes.unref().take(n).to_set(), *node, id, targets@, undone);
            n = n+1;
        }
    }
}
