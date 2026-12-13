use super::{Document, NodeId, placement::DocumentError, walk};
use std::collections::BTreeMap;
#[cfg(verus_keep_ghost)]
use crate::{
    preorder::{complete, preorder},
    reservations::{mapping, stable},
    reserved_ids::valid,
    wrap::sound,
};
#[cfg(verus_keep_ghost)]
use vstd::{
    laws_cmp::{obeys_cmp, obeys_cmp_concrete_eq},
    prelude::*,
    std_specs::btree::{btree_map_wf, lemma_btree_map_insert_ensures_if_obeys_cmp_concrete_eq},
};

#[cfg(verus_keep_ghost)]
verus! {
type Keys<K> = spec_fn(NodeId) -> Option<K>;

pub(crate) open spec fn distinct<K>(doc: Document, keys: Keys<K>) -> bool {
    let live = doc.arena.nodes@;
    &&& forall|x: NodeId| #[trigger] live.contains_key(x.0) ==> keys(x).is_some()
    &&& forall|x: NodeId, y: NodeId| live.contains_key(x.0) && live.contains_key(y.0)
        && #[trigger] keys(x) == #[trigger] keys(y) ==> x == y
}

pub(crate) open spec fn bindings<K>(doc: Document, keys: Keys<K>, known: Map<K, NodeId>) -> bool {
    let live = doc.arena.nodes@;
    &&& forall|x: NodeId| #[trigger] live.contains_key(x.0) ==> {
        &&& keys(x).is_some()
        &&& known.contains_key(keys(x).unwrap()) && known[keys(x).unwrap()] == x
    }
    &&& forall|k: K| #[trigger] known.contains_key(k) ==>
        live.contains_key(known[k].0) && keys(known[k]) == Some(k)
}

pub(crate) open spec fn prefix<K>(ids: Seq<NodeId>, n: int, keys: Keys<K>, known: Map<K, NodeId>) -> bool {
    &&& known.len() == n
    &&& forall|i: int| 0 <= i < n ==> {
        let id = #[trigger] ids[i];
        &&& keys(id).is_some()
        &&& known.contains_key(keys(id).unwrap()) && known[keys(id).unwrap()] == id
    }
    &&& forall|k: K| #[trigger] known.contains_key(k) ==>
        keys(known[k]) == Some(k) && (exists|i: int| 0 <= i < n && #[trigger] ids[i] == known[k])
}

pub(crate) open spec fn rejected<K>(doc: Document, keys: Keys<K>, error: DocumentError) -> bool {
    exists|ids: Seq<NodeId>, stacks: Seq<Seq<NodeId>>, n: int, known: Map<K, NodeId>|
        #[trigger] preorder(doc, ids, stacks) && 0 <= n < ids.len()
        && #[trigger] prefix(ids, n, keys, known)
        && (keys(ids[n]).is_none() || known.contains_key(keys(ids[n]).unwrap()))
        && error == DocumentError::NodeUnavailable(ids[n])
}

proof fn extend<K>(ids: Seq<NodeId>, n: int, keys: Keys<K>, known: Map<K, NodeId>, k: K)
    requires 0 <= n < ids.len(), prefix(ids, n, keys, known),
        keys(ids[n]) == Some(k), !known.contains_key(k),
    ensures prefix(ids, n+1, keys, known.insert(k, ids[n])),
{
    let next = known.insert(k, ids[n]);
    assert forall|i: int| 0 <= i < n+1 implies {
        let id = #[trigger] ids[i];
        &&& keys(id).is_some()
        &&& next.contains_key(keys(id).unwrap()) && next[keys(id).unwrap()] == id
    } by {
        if i < n { assert(known.contains_key(keys(ids[i]).unwrap())); }
    }
    assert forall|x: K| #[trigger] next.contains_key(x) implies
        keys(next[x]) == Some(x) && (exists|i: int| 0 <= i < n+1 && #[trigger] ids[i] == next[x]) by {
        if x != k {
            assert(known.contains_key(x));
            let j = choose|j: int| 0 <= j < n && #[trigger] ids[j] == known[x];
            assert(ids[j] == next[x]);
        }
    }
}

proof fn failed<K>(
    doc: Document, ids: Seq<NodeId>, stacks: Seq<Seq<NodeId>>, n: int,
    keys: Keys<K>, known: Map<K, NodeId>,
)
    requires preorder(doc, ids, stacks), 0 <= n < ids.len(), prefix(ids, n, keys, known),
        keys(ids[n]).is_none() || known.contains_key(keys(ids[n]).unwrap()),
    ensures !distinct(doc, keys), rejected(doc, keys, DocumentError::NodeUnavailable(ids[n])),
{
    assert(ids.contains(ids[n]));
    assert(doc.arena.nodes@.contains_key(ids[n].0));
    if let Some(k) = keys(ids[n]) {
        let j = choose|j: int| 0 <= j < n && #[trigger] ids[j] == known[k];
        assert(ids.contains(ids[j]));
        assert(doc.arena.nodes@.contains_key(ids[j].0));
        assert(keys(ids[j]) == keys(ids[n]));
        assert(ids[j] != ids[n]);
    }
}

proof fn finish<K>(
    doc: Document, ids: Seq<NodeId>, stacks: Seq<Seq<NodeId>>, keys: Keys<K>, known: Map<K, NodeId>,
)
    requires sound(doc), preorder(doc, ids, stacks), prefix(ids, ids.len() as int, keys, known),
    ensures bindings(doc, keys, known), valid(doc.arena.next_id, known), distinct(doc, keys),
{
    let live = doc.arena.nodes@;
    assert forall|x: NodeId| #[trigger] live.contains_key(x.0) implies {
        &&& keys(x).is_some()
        &&& known.contains_key(keys(x).unwrap()) && known[keys(x).unwrap()] == x
    } by {
        assert(ids.contains(x));
        assert(ids[ids.index_of(x)] == x);
    }
    assert forall|k: K| #[trigger] known.contains_key(k) implies
        live.contains_key(known[k].0) && keys(known[k]) == Some(k) by {
        let i = choose|i: int| 0 <= i < ids.len() && #[trigger] ids[i] == known[k];
        assert(ids.contains(known[k]));
    }
    assert forall|x: K, y: K| known.contains_key(x) && known.contains_key(y)
        && #[trigger] known[x] == #[trigger] known[y] implies x == y by {
        assert(keys(known[x]) == Some(x));
        assert(keys(known[y]) == Some(y));
    }
    assert(known.is_injective());
}
}

impl Document {
    // Use document order so the first missing or repeated key determines
    // the error independently of the arena's iteration order.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires sound(*self), stable(key), obeys_cmp::<K>(), obeys_cmp_concrete_eq::<K>(),
        ensures
            r.is_ok() == distinct(*self, mapping(key)),
            r matches Err(error) ==> rejected(*self, mapping(key), error),
            r matches Ok(known) ==> {
                &&& btree_map_wf(&known) && valid(self.arena.next_id, known@)
                &&& known@.len() == self.arena.nodes@.dom().len()
                &&& bindings(*self, mapping(key), known@)
            },
    ))]
    pub(crate) fn seed_ids<K: Ord + Copy, F: Fn(NodeId) -> Option<K>>(
        &self,
        key: F,
    ) -> Result<BTreeMap<K, NodeId>, DocumentError> {
        let mut known = BTreeMap::new();
        let mut pending = Vec::new();
        walk::descend(&mut pending, &self.blocks);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            complete(*self);
            let ghost (ids, stacks) = choose|ids: Seq<NodeId>, stacks: Seq<Seq<NodeId>>|
                #[trigger] preorder(*self, ids, stacks);
            let ghost mut n = 0int;
            assert(pending@ =~= self.blocks@.reverse());
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                sound(*self), stable(key), obeys_cmp::<K>(), obeys_cmp_concrete_eq::<K>(),
                preorder(*self, ids, stacks), 0 <= n <= ids.len(), pending@ == stacks[n],
                btree_map_wf(&known), prefix(ids, n, mapping(key), known@),
            decreases ids.len() - n,
        ))]
        while !pending.is_empty() {
            #[cfg(verus_keep_ghost)]
            proof! {
                if n == ids.len() { assert(stacks[n] == stacks.last()); }
                assert(stacks[n].last() == ids[n]);
                assert(ids.contains(ids[n]));
                assert(self.arena.nodes@.contains_key(ids[n].0));
            }
            let node = walk::pop_live(&self.arena, &mut pending).expect("linked document node");
            let id = node.id;
            let shared = key(id);
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(id == ids[n]);
                assert(key.ensures((id,), shared));
                assert(mapping(key)(id) == shared);
            }
            let Some(k) = shared else {
                #[cfg(verus_keep_ghost)]
                proof! { failed(*self, ids, stacks, n, mapping(key), known@); }
                return Err(DocumentError::NodeUnavailable(id));
            };
            #[cfg(verus_keep_ghost)]
            proof_decl! { let ghost old = known; }
            let previous = known.insert(k, id);
            #[cfg(verus_keep_ghost)]
            proof! { lemma_btree_map_insert_ensures_if_obeys_cmp_concrete_eq(&old, &known, k, id, previous); }
            if previous.is_some() {
                #[cfg(verus_keep_ghost)]
                proof! { failed(*self, ids, stacks, n, mapping(key), old@); }
                return Err(DocumentError::NodeUnavailable(id));
            }
            walk::descend(&mut pending, &node.children);
            #[cfg(verus_keep_ghost)]
            proof! {
                extend(ids, n, mapping(key), old@, k);
                n = n + 1;
            }
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(n == ids.len());
            finish(*self, ids, stacks, mapping(key), known@);
        }
        Ok(known)
    }
}
