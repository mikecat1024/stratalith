use super::{
    Document, NodeId,
    reservations::{BindingError, publish_bindings},
};
use crate::{Edit, remap::Change};
use std::collections::BTreeMap;
#[cfg(verus_keep_ghost)]
use crate::{
    assigned_prefix, structural_batch as structural,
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

#[cfg(verus_keep_ghost)]
verus! {
pub(crate) open spec fn supported(a: Document, xs: Seq<Edit>) -> bool {
    sound(a) && if single_replace(xs) { replacement_fits(a, xs[0]) } else { structural::batch(a, xs) }
}

pub(crate) open spec fn written<E>(
    a: Document, b: Document, xs: Seq<Edit>, r: Result<Vec<Change>, E>,
) -> bool {
    &&& sound(b)
    &&& if single_replace(xs) {
        replaced(a, b, xs[0], r)
    } else {
        &&& r.is_err() ==> b == a
        &&& structural::outcome(a, xs, match r { Ok(cs) => Some((b, cs@)), Err(_) => None })
    }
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
                Ok(_) => supported(*old(self), edits@),
            },
        ensures
            btree_map_wf(final(known)), old(known)@.submap_of(final(known)@),
            r.is_err() ==> *final(known) == *old(known),
            single_replace(edits@) ==> final(known)@ == old(known)@,
            valid(final(self).arena.next_id, final(known)@),
            assigned_prefix::bound(*old(self), old(known)@) ==> assigned_prefix::bound(*final(self), final(known)@),
            match plan(old(self).arena.next_id, old(known)@, mapping(key), edits@, edits@.len() as int) {
                Err(e) => *final(self) == *old(self) && *final(known) == *old(known)
                    && (r matches Err(error) && reject.ensures((e,), error)),
                Ok(fresh) => {
                    &&& written(*old(self), *final(self), edits@, r)
                    &&& r.is_ok() ==> {
                        &&& final(known)@ == old(known)@.union_prefer_right(fresh)
                        &&& final(self).arena.next_id == old(self).arena.next_id + fresh.len()
                        &&& crate::reserved_ids::covers(old(known)@, fresh, mapping(key), edits@, edits@.len() as int)
                    }
                },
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
                requires supported(*old(doc), batch@),
                ensures written(*old(doc), *final(doc), batch@, r),
            ))]
            |doc: &mut Document, batch: Vec<Edit>| -> Result<Vec<Change>, H::Error> {
                doc.apply_edits::<H>(batch, None)
            }
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            let wanted = plan(self.arena.next_id, known@, mapping(key), edits@, edits@.len() as int);
            if single_replace(edits@) {
                reveal_with_fuel(plan, 2);
                assert(wanted == Ok(Map::empty()));
            }
        }
        let result = self.apply_projection(known, edits, key, reject, write);
        #[cfg(verus_keep_ghost)]
        proof! {
            let start = old(self).arena.next_id;
            let n = edits@.len() as int;
            if let Ok(fresh) = plan(start, old(known)@, mapping(key), edits@, n) {
                let d = choose|d: &mut Document| *d == *old(self) && *final(d) == *self
                    && #[trigger] write.ensures((d, edits), result);
                assert(written(*old(self), *self, edits@, result));
                if single_replace(edits@) {
                    assert(fresh == Map::empty());
                    assert(known@ =~= old(known)@);
                    assert(self.arena.nodes@.dom() =~= old(self).arena.nodes@.dom());
                } else if result.is_ok() {
                    assigned_prefix::agrees(start, old(known)@, mapping(key), edits@, n, fresh);
                    assert(self.arena.next_id == assigned_prefix::cursor(start, edits@, n));
                    if assigned_prefix::bound(*old(self), old(known)@) {
                        assigned_prefix::retained(*old(self), *self, old(known)@, fresh,
                            mapping(key), edits@, result.unwrap()@);
                    }
                }
            }
        }
        result
    }
}
