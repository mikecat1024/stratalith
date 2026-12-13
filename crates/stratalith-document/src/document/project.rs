use super::{
    Document, NodeId,
    reservations::{BindingError, publish_bindings},
};
use crate::{Edit, remap::Change};
use std::collections::BTreeMap;
#[cfg(verus_keep_ghost)]
use crate::{
    reservations::{mapping, original, plan, stable},
    reserved_ids::{extension, valid},
    trace::{replaced, replacement_fits, single_replace},
    wrap::sound,
};
#[cfg(verus_keep_ghost)]
use vstd::{
    laws_cmp::{obeys_cmp, obeys_cmp_concrete_eq},
    prelude::*,
    std_specs::btree::{btree_map_wf, lemma_btree_map_get_ensures_if_obeys_cmp_concrete_eq},
};

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires obeys_cmp::<K>(), obeys_cmp_concrete_eq::<K>(), btree_map_wf(known),
    ensures r == if known@.contains_key(*key) { Some(known@[*key]) } else { None },
))]
pub(crate) fn assigned_id<K: Ord>(known: &BTreeMap<K, NodeId>, key: &K) -> Option<NodeId> {
    let id = known.get(key);
    #[cfg(verus_keep_ghost)]
    proof! { lemma_btree_map_get_ensures_if_obeys_cmp_concrete_eq(known, key, id); }
    match id {
        Some(id) => Some(*id),
        None => None,
    }
}

impl Document {
    // Rejection before the write leaves both inputs untouched. During a write
    // the edit handler owns tree atomicity and has no access to the bindings.
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            obeys_cmp::<K>(), obeys_cmp_concrete_eq::<K>(), btree_map_wf(old(known)),
            stable(key), valid(old(self).arena.next_id, old(known)@),
            match plan(old(self).arena.next_id, old(known)@, mapping(key), edits@, edits@.len() as int) {
                Err(e) => reject.requires((e,)),
                Ok(_) => forall|d: &mut Document| *d == *old(self) ==> #[trigger] write.requires((d, edits)),
            },
        ensures
            btree_map_wf(final(known)), old(known)@.submap_of(final(known)@),
            r.is_err() ==> *final(known) == *old(known),
            match plan(old(self).arena.next_id, old(known)@, mapping(key), edits@, edits@.len() as int) {
                Err(e) => *final(self) == *old(self) && (r matches Err(error) && reject.ensures((e,), error)),
                Ok(fresh) => {
                    &&& exists|d: &mut Document| *d == *old(self) && *final(d) == *final(self)
                        && #[trigger] write.ensures((d, edits), r)
                    &&& r.is_ok() ==> {
                        &&& extension(old(self).arena.next_id, old(known)@, fresh)
                        &&& crate::reserved_ids::covers(old(known)@, fresh, mapping(key), edits@, edits@.len() as int)
                        &&& final(known)@ == old(known)@.union_prefer_right(fresh)
                        &&& valid((old(self).arena.next_id + fresh.len()) as u64, final(known)@)
                        &&& forall|i: int| 0 <= i < edits.len() ==>
                            original(old(self).arena.next_id, old(known)@, mapping(key), #[trigger] edits@[i])
                    }
                },
            },
    ))]
    fn apply_projection<K: Ord + Copy, T, E>(
        &mut self,
        known: &mut BTreeMap<K, NodeId>,
        edits: Vec<Edit>,
        key: impl Fn(NodeId) -> Option<K>,
        reject: impl FnOnce(BindingError) -> E,
        write: impl FnOnce(&mut Document, Vec<Edit>) -> Result<T, E>,
    ) -> Result<T, E> {
        let pending = match self.reserve_bindings(known, &edits, key) {
            Ok(pending) => pending,
            Err(error) => return Err(reject(error)),
        };
        let result = write(self, edits)?;
        publish_bindings(known, &pending);
        Ok(result)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            obeys_cmp::<K>(), obeys_cmp_concrete_eq::<K>(), btree_map_wf(old(known)),
            stable(key), valid(old(self).arena.next_id, old(known)@),
            match plan(old(self).arena.next_id, old(known)@, mapping(key), edits@, edits@.len() as int) {
                Err(e) => reject.requires((e,)),
                Ok(_) => sound(*old(self)) && single_replace(edits@) && replacement_fits(*old(self), edits@[0]),
            },
        ensures
            btree_map_wf(final(known)), final(known)@ == old(known)@,
            valid(final(self).arena.next_id, final(known)@),
            match plan(old(self).arena.next_id, old(known)@, mapping(key), edits@, edits@.len() as int) {
                Err(e) => *final(self) == *old(self) && *final(known) == *old(known)
                    && (r matches Err(error) && reject.ensures((e,), error)),
                Ok(_) => sound(*final(self)) && replaced(*old(self), *final(self), edits@[0], r),
            },
    ))]
    pub(crate) fn project_edits<H: super::wrap::EditHandler, K: Ord + Copy>(
        &mut self,
        known: &mut BTreeMap<K, NodeId>,
        edits: Vec<Edit>,
        key: impl Fn(NodeId) -> Option<K>,
        reject: impl FnOnce(BindingError) -> H::Error,
    ) -> Result<Vec<Change>, H::Error> {
        let write = {
            #[cfg_attr(verus_keep_ghost, verus_spec(r =>
                requires sound(*old(doc)), single_replace(batch@), replacement_fits(*old(doc), batch@[0]),
                ensures sound(*final(doc)), replaced(*old(doc), *final(doc), batch@[0], r),
            ))]
            |doc: &mut Document, batch: Vec<Edit>| -> Result<Vec<Change>, H::Error> {
                doc.apply_edits::<H>(batch, None)
            }
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            let wanted = plan(self.arena.next_id, known@, mapping(key), edits@, edits@.len() as int);
            if wanted.is_ok() {
                reveal_with_fuel(plan, 2);
                assert(wanted == Ok(Map::empty()));
            }
        }
        let result = self.apply_projection(known, edits, key, reject, write);
        #[cfg(verus_keep_ghost)]
        proof! {
            if plan(old(self).arena.next_id, old(known)@, mapping(key), edits@, edits@.len() as int).is_ok() {
                let d = choose|d: &mut Document| *d == *old(self) && *final(d) == *self
                    && #[trigger] write.ensures((d, edits), result);
                assert(replaced(*old(self), *self, edits@[0], result));
                assert(known@ =~= old(known)@);
            }
        }
        result
    }
}
