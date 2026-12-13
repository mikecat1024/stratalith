use super::{Document, NodeId, placement::DocumentError};
use crate::Edit;
use std::collections::BTreeMap;
#[cfg(verus_keep_ghost)]
use super::registry::approved;
#[cfg(verus_keep_ghost)]
use vstd::{
    laws_cmp::{obeys_cmp, obeys_cmp_concrete_eq},
    prelude::*,
    std_specs::{
        btree::{btree_map_wf, lemma_btree_map_insert_ensures_if_obeys_cmp_concrete_eq},
        iter::IteratorSpec,
    },
};

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
pub(crate) enum BindingError {
    Unavailable(DocumentError),
    Unsupported,
}

#[cfg(verus_keep_ghost)]
verus! {
#[verifier::prophetic]
pub(crate) open spec fn mapping<K, F: Fn(NodeId) -> Option<K>>(f: F) -> spec_fn(NodeId) -> Option<K> {
    |id: NodeId| choose|k: Option<K>| f.ensures((id,), k)
}

#[verifier::prophetic]
pub(crate) open spec fn stable<K, F: Fn(NodeId) -> Option<K>>(f: F) -> bool {
    forall|id: NodeId| #![trigger f.requires((id,))] #![trigger mapping(f)(id)] {
        &&& f.requires((id,))
        &&& forall|k: Option<K>| f.ensures((id,), k) ==> mapping(f)(id) == k
    }
}

// Reserve new numbers in insertion order. Existing numbers require their
// original shared key even if the corresponding node is currently hidden.
pub(crate) open spec fn plan<K>(
    next: u64, known: Map<K, NodeId>, keys: spec_fn(NodeId) -> Option<K>, xs: Seq<Edit>, n: int,
) -> Result<Map<K, NodeId>, BindingError>
    decreases n,
{
    if n <= 0 { Ok(Map::empty()) } else {
        match plan(next, known, keys, xs, n-1) {
            Err(e) => Err(e),
            Ok(fresh) => match xs[n-1] {
                Edit::InsertNode { id, .. } => match keys(id) {
                    Some(k) if approved(next, known, fresh, id, k) =>
                        Ok(if id.0 < next || fresh.contains_key(k) { fresh } else { fresh.insert(k, id) }),
                    _ => Err(BindingError::Unavailable(DocumentError::NodeUnavailable(id))),
                },
                Edit::RemoveNode(_) | Edit::ReplaceNodeText { .. } => Ok(fresh),
                _ => Err(BindingError::Unsupported),
            },
        }
    }
}

proof fn rejected<K>(
    next: u64, known: Map<K, NodeId>, keys: spec_fn(NodeId) -> Option<K>, xs: Seq<Edit>,
    i: int, n: int, reason: BindingError,
)
    requires 0 <= i <= n, plan(next, known, keys, xs, i) == Err(reason),
    ensures plan(next, known, keys, xs, n) == Err(reason),
    decreases n-i,
{
    if i < n { rejected(next, known, keys, xs, i, n-1, reason); }
}

pub(crate) open spec fn original<K>(
    next: u64, known: Map<K, NodeId>, keys: spec_fn(NodeId) -> Option<K>, edit: Edit,
) -> bool {
    match edit {
        Edit::InsertNode { id, .. } if id.0 < next =>
            keys(id) matches Some(k) && known.contains_key(k) && known[k] == id,
        _ => true,
    }
}
}

impl Document {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires obeys_cmp::<K>(), obeys_cmp_concrete_eq::<K>(), btree_map_wf(known), stable(key),
        ensures
            match r {
                Ok(fresh) => btree_map_wf(&fresh) && plan(self.arena.next_id, known@, mapping(key),
                    edits@, edits@.len() as int) == Ok(fresh@)
                    && crate::reserved_ids::extension(self.arena.next_id, known@, fresh@)
                    && crate::reserved_ids::covers(known@, fresh@, mapping(key), edits@, edits@.len() as int),
                Err(e) => plan(self.arena.next_id, known@, mapping(key), edits@, edits@.len() as int) == Err(e),
            },
            r.is_ok() ==> forall|i: int| 0 <= i < edits.len() ==>
                original(self.arena.next_id, known@, mapping(key), #[trigger] edits@[i]),
    ))]
    pub(crate) fn reserve_bindings<K: Ord + Copy, F: Fn(NodeId) -> Option<K>>(
        &self,
        known: &BTreeMap<K, NodeId>,
        edits: &[Edit],
        key: F,
    ) -> Result<BTreeMap<K, NodeId>, BindingError> {
        let mut pending = BTreeMap::new();
        let mut i = 0;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                i <= edits.len(), btree_map_wf(&pending),
                stable(key), btree_map_wf(known), obeys_cmp::<K>(), obeys_cmp_concrete_eq::<K>(),
                plan(self.arena.next_id, known@, mapping(key), edits@, i as int) == Ok(pending@),
                forall|j: int| 0 <= j < i ==> original(self.arena.next_id, known@, mapping(key),
                    #[trigger] edits@[j]),
            decreases edits.len() - i,
        ))]
        while i < edits.len() {
            let result = match &edits[i] {
                Edit::InsertNode { id, .. } => {
                    let shared = key(*id);
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        assert(key.ensures((*id,), shared));
                        assert(mapping(key)(*id) == shared);
                    }
                    match shared {
                        Some(k) => match self.approve_binding(known, &mut pending, *id, k) {
                            Ok(()) => Ok(()),
                            Err(e) => Err(BindingError::Unavailable(e)),
                        },
                        None => Err(BindingError::Unavailable(DocumentError::NodeUnavailable(*id))),
                    }
                }
                Edit::RemoveNode(_) | Edit::ReplaceNodeText { .. } => Ok(()),
                _ => Err(BindingError::Unsupported),
            };
            if let Err(e) = result {
                #[cfg(verus_keep_ghost)]
                proof! {
                    rejected(self.arena.next_id, known@, mapping(key), edits@, i+1, edits.len() as int, e);
                }
                return Err(e);
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(original(self.arena.next_id, known@, mapping(key), edits@[i as int]));
            }
            i += 1;
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            crate::reserved_ids::establish(
                self.arena.next_id, known@, mapping(key), edits@, edits@.len() as int, pending@,
            );
        }
        Ok(pending)
    }
}

// Publish only after the tree commit. Visiting the new keys avoids copying
// the session's previous assignments on each edit.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires
        obeys_cmp::<K>(), obeys_cmp_concrete_eq::<K>(),
        btree_map_wf(old(known)), btree_map_wf(pending),
    ensures
        btree_map_wf(final(known)),
        final(known)@ == old(known)@.union_prefer_right(pending@),
))]
pub(crate) fn publish_bindings<K: Ord + Copy>(
    known: &mut BTreeMap<K, NodeId>,
    pending: &BTreeMap<K, NodeId>,
) {
    let mut iter = pending.iter();
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost rows = iter.remaining();
        let ghost mut n = 0int;
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            0 <= n <= rows.len(), iter.remaining() == rows.skip(n),
            obeys_cmp::<K>(), obeys_cmp_concrete_eq::<K>(), btree_map_wf(known),
            forall|k: K| #[trigger] pending@.contains_key(k) ==> rows.contains((&k, &pending@[k])),
            forall|j: int| 0 <= j < rows.len() ==>
                pending@.contains_key(*(#[trigger] rows[j]).0) && pending@[*rows[j].0] == *rows[j].1,
            forall|k: K| !(#[trigger] pending@.contains_key(k)) ==> {
                &&& known@.contains_key(k) == old(known)@.contains_key(k)
                &&& old(known)@.contains_key(k) ==> known@[k] == old(known)@[k]
            },
            forall|j: int| 0 <= j < n ==>
                known@.contains_key(*(#[trigger] rows[j]).0) && known@[*rows[j].0] == *rows[j].1,
        decreases rows.len() - n,
    ))]
    loop {
        let Some((key, id)) = iter.next() else {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert forall|k: K| #[trigger] pending@.contains_key(k) implies
                    known@.contains_key(k) && known@[k] == pending@[k] by {
                    let j = choose|j: int| 0 <= j < rows.len() && rows[j] == (&k, &pending@[k]);
                    assert(known@.contains_key(*rows[j].0));
                }
                let merged = old(known)@.union_prefer_right(pending@);
                assert forall|k: K| #[trigger] known@.dom().contains(k) == merged.dom().contains(k)
                    && (known@.dom().contains(k) ==> known@[k] == merged[k]) by {
                    if pending@.contains_key(k) {
                        assert(known@.contains_key(k));
                    } else {
                        assert(known@.contains_key(k) == old(known)@.contains_key(k));
                    }
                }
                assert(known@ =~= merged);
            }
            return;
        };
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost prior = *known; }
        let _prev = known.insert(*key, *id);
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_btree_map_insert_ensures_if_obeys_cmp_concrete_eq(&prior, known, *key, *id, _prev);
            assert((key, id) == rows[n]);
            assert(iter.remaining() =~= rows.skip(n+1));
            n = n+1;
        }
    }
}
