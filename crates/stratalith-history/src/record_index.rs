use std::collections::BTreeMap;
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, laws_cmp::{obeys_cmp, obeys_cmp_concrete_eq}, std_specs::btree::*};

#[cfg(verus_keep_ghost)]
verus! {
pub(crate) open spec fn valid<K: Ord>(index: &BTreeMap<K, usize>, len: int) -> bool {
    &&& obeys_cmp::<K>()
    &&& obeys_cmp_concrete_eq::<K>()
    &&& btree_map_inv(index)
    &&& forall|key: K| index@.contains_key(key) ==> (#[trigger] index@[key]) < len
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires valid(index, records.len() as int),
    ensures r.is_some() == index@.contains_key(*id),
        r.is_some() ==> *r.unwrap() == records@[index@[*id] as int],
))]
pub(crate) fn lookup<'a, K: Ord, R>(
    index: &BTreeMap<K, usize>, records: &'a [R], id: &K,
) -> Option<&'a R> {
    let found = index.get(id);
    #[cfg(verus_keep_ghost)]
    proof! { lemma_btree_map_get_ensures_if_obeys_cmp_concrete_eq(index, id, found); }
    match found {
        Some(&i) => Some(&records[i]),
        None => None,
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(
    requires valid(old(index), old(records)@.len() as int), !old(index)@.contains_key(id),
    ensures valid(final(index), final(records)@.len() as int),
        final(records)@ == old(records)@.push(record),
        final(index)@ == old(index)@.insert(id, old(records)@.len() as usize),
))]
pub(crate) fn commit<K: Ord, R>(
    index: &mut BTreeMap<K, usize>, records: &mut Vec<R>, id: K, record: R,
) {
    let position = records.len();
    records.push(record);
    let _previous = index.insert(id, position);
    #[cfg(verus_keep_ghost)]
    proof! {
        lemma_btree_map_insert_ensures_if_obeys_cmp_concrete_eq(old(index), index, id, position, _previous);
        assert forall|k: K| index@.contains_key(k) implies (#[trigger] index@[k]) < records@.len() by {
            if k != id { assert(old(index)@[k] < position); }
        }
    }
}

#[cfg(verus_keep_ghost)]
use vstd::std_specs::cmp::*;

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
pub(crate) enum Admission<E> {
    Duplicate,
    Conflict,
    Attempted(Result<(), E>),
}

// Only a fresh ID needs a callable edit. No history mutation occurs here.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires existing.is_none() ==> apply.requires(()),
    ensures match r {
        Admission::Duplicate => existing.is_some()
            && (R::obeys_eq_spec() ==> existing.unwrap().eq_spec(record)),
        Admission::Conflict => existing.is_some()
            && (R::obeys_eq_spec() ==> !existing.unwrap().eq_spec(record)),
        Admission::Attempted(outcome) => existing.is_none() && apply.ensures((), outcome),
    },
))]
pub(crate) fn apply_new<R: Eq, E, F: FnOnce() -> Result<(), E>>(
    existing: Option<&R>, record: &R, apply: F,
) -> Admission<E> {
    let attempt = {
        #[cfg_attr(verus_keep_ghost, verus_spec(r =>
            requires apply.requires(()),
            ensures apply.ensures((), r),
        ))]
        |_: &(), _: &mut ()| -> Result<(), E> { apply() }
    };
    apply_new_with(existing, record, &(), &mut (), attempt)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires existing.is_none() ==>
        (forall|s: &mut S| *s == *old(state) ==> #[trigger] apply.requires((log, s))),
    ensures existing.is_some() ==> *final(state) == *old(state),
        match r {
            Admission::Duplicate => existing.is_some()
                && (R::obeys_eq_spec() ==> existing.unwrap().eq_spec(record)),
            Admission::Conflict => existing.is_some()
                && (R::obeys_eq_spec() ==> !existing.unwrap().eq_spec(record)),
            Admission::Attempted(outcome) => existing.is_none() &&
                (exists|s: &mut S| *s == *old(state) && *final(s) == *final(state)
                    && #[trigger] apply.ensures((log, s), outcome)),
        },
))]
pub(crate) fn apply_new_with<R: Eq, L, S, E, F: FnOnce(&L, &mut S) -> Result<(), E>>(
    existing: Option<&R>, record: &R, log: &L, state: &mut S, apply: F,
) -> Admission<E> {
    if let Some(prior) = existing {
        return if prior == record {
            Admission::Duplicate
        } else {
            Admission::Conflict
        };
    }
    Admission::Attempted(apply(log, state))
}
