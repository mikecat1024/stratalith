use super::{Document, NodeId, placement::DocumentError};
use std::collections::BTreeMap;
#[cfg(verus_keep_ghost)]
use vstd::{
    laws_cmp::{obeys_cmp, obeys_cmp_concrete_eq},
    prelude::*,
    std_specs::btree::*,
};

#[cfg(verus_keep_ghost)]
verus! {
pub(crate) open spec fn approved<K>(
    next: u64, known: Map<K, NodeId>, pending: Map<K, NodeId>, id: NodeId, key: K,
) -> bool {
    if id.0 < next {
        known.contains_key(key) && known[key] == id
    } else {
        &&& id.0 < u64::MAX
        &&& !known.contains_key(key)
        &&& if pending.contains_key(key) {
            pending[key] == id
        } else {
            id.0 == next + pending.len()
        }
    }
}
}

impl Document {
    // Restoring a deleted node requires its original stable key. New keys
    // reserve consecutive IDs without advancing the document's allocator.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            obeys_cmp::<K>(), obeys_cmp_concrete_eq::<K>(),
            btree_map_wf(known), btree_map_wf(old(pending)),
        ensures
            btree_map_wf(final(pending)),
            r == if approved(self.arena.next_id, known@, old(pending)@, id, key) {
                Ok(())
            } else { Err(DocumentError::NodeUnavailable(id)) },
            if r.is_ok() && id.0 >= self.arena.next_id && !old(pending)@.contains_key(key) {
                final(pending)@ == old(pending)@.insert(key, id)
            } else {
                *final(pending) == *old(pending)
            },
    ))]
    pub(crate) fn approve_binding<K: Ord + Copy>(
        &self,
        known: &BTreeMap<K, NodeId>,
        pending: &mut BTreeMap<K, NodeId>,
        id: NodeId,
        key: K,
    ) -> Result<(), DocumentError> {
        let prior = known.get(&key);
        #[cfg(verus_keep_ghost)]
        proof! { lemma_btree_map_get_ensures_if_obeys_cmp_concrete_eq(known, &key, prior); }
        if self.previously_issued(id) {
            return if matches!(prior, Some(bound) if *bound == id) {
                Ok(())
            } else {
                Err(DocumentError::NodeUnavailable(id))
            };
        }
        if prior.is_some() || id.0 == u64::MAX {
            return Err(DocumentError::NodeUnavailable(id));
        }
        // A move may remove and reinsert a node created in this transaction.
        let reserved = pending.get(&key);
        #[cfg(verus_keep_ghost)]
        proof! { lemma_btree_map_get_ensures_if_obeys_cmp_concrete_eq(pending, &key, reserved); }
        if let Some(bound) = reserved {
            return if *bound == id {
                Ok(())
            } else {
                Err(DocumentError::NodeUnavailable(id))
            };
        }
        if id.0 - self.arena.next_id != pending.len() as u64 {
            return Err(DocumentError::NodeUnavailable(id));
        }
        let _old = pending.insert(key, id);
        #[cfg(verus_keep_ghost)]
        proof! {
            lemma_btree_map_insert_ensures_if_obeys_cmp_concrete_eq(old(pending), pending, key, id, _old);
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::kind;

    #[test]
    fn only_the_original_key_can_keep_or_restore_an_id() {
        let mut doc = Document::new();
        let id = doc.insert_top_level_block(0, kind::Paragraph).unwrap();
        let known = BTreeMap::from([('a', id)]);
        let mut pending = BTreeMap::new();
        let next = doc.unissued_node_ids().next().unwrap();
        doc.approve_binding(&known, &mut pending, id, 'a').unwrap();
        doc.remove_node(id).unwrap();
        doc.approve_binding(&known, &mut pending, next, 'b').unwrap();
        doc.approve_binding(&known, &mut pending, id, 'a').unwrap();
        assert_eq!(
            doc.approve_binding(&known, &mut pending, id, 'c'),
            Err(DocumentError::NodeUnavailable(id)),
        );
        assert_eq!(pending, BTreeMap::from([('b', next)]));
        assert_eq!(doc.unissued_node_ids().next(), Some(next));
        assert!(doc.node(id).is_none());
    }

    #[test]
    fn new_bindings_reject_skipped_ids_reassigned_keys_and_the_reserved_maximum() {
        let mut doc = Document::new();
        doc.arena.next_id = u64::MAX - 2;
        let known = BTreeMap::from([('a', NodeId(0))]);
        let mut pending = BTreeMap::new();
        let first = NodeId(u64::MAX - 2);
        let last = NodeId(u64::MAX - 1);
        assert_eq!(
            doc.approve_binding(&known, &mut pending, last, 'b'),
            Err(DocumentError::NodeUnavailable(last)),
        );
        doc.approve_binding(&known, &mut pending, first, 'b').unwrap();
        for (id, key) in [(last, 'a'), (last, 'b'), (first, 'c')] {
            assert_eq!(
                doc.approve_binding(&known, &mut pending, id, key),
                Err(DocumentError::NodeUnavailable(id)),
            );
            assert_eq!(pending, BTreeMap::from([('b', first)]));
        }
        doc.approve_binding(&known, &mut pending, last, 'c').unwrap();
        doc.approve_binding(&known, &mut pending, first, 'b').unwrap();
        doc.approve_binding(&known, &mut pending, last, 'c').unwrap();
        let exhausted = NodeId(u64::MAX);
        assert_eq!(
            doc.approve_binding(&known, &mut pending, exhausted, 'd'),
            Err(DocumentError::NodeUnavailable(exhausted)),
        );
        assert_eq!(pending, BTreeMap::from([('b', first), ('c', last)]));
    }
}
