use super::{OperationId, TextReplica};
use std::collections::BTreeMap;
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, std_specs::btree::btree_map_wf};

pub(crate) type Texts = BTreeMap<OperationId, TextReplica>;

#[cfg(verus_keep_ghost)]
verus! {
broadcast use vstd::std_specs::btree::lemma_btree_map_get_ensures_if_obeys_cmp_concrete_eq;

pub(crate) open spec fn valid(texts: &Texts) -> bool {
    &&& btree_map_wf(texts)
    &&& forall|id: OperationId| #[trigger] texts@.contains_key(id) ==> texts@[id].ready()
}

pub(crate) open spec fn active(texts: &Texts, id: OperationId) -> Option<bool> {
    if texts@.contains_key(id) { Some(texts@[id].rendered().len() > 0) } else { None }
}

pub(crate) open spec fn body(texts: &Texts, id: OperationId, value: Option<String>) -> bool {
    &&& value.is_some() == texts@.contains_key(id)
    &&& value.is_some() ==> value.unwrap()@ == texts@[id].rendered()
}

pub(crate) proof fn from_effects(log: &crate::document_log::Log, effects: &crate::selective::Effects)
    requires crate::document_effects::ready(log, effects),
    ensures valid(&effects.texts),
{
    assert forall|id: OperationId| #[trigger] effects.texts@.contains_key(id)
        implies effects.texts@[id].ready() by {
        crate::text_replica::validity(&effects.texts@[id]);
    }
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires valid(texts),
    ensures r == active(texts, id),
))]
pub(super) fn live(texts: &Texts, id: OperationId) -> Option<bool> {
    #[cfg(verus_keep_ghost)]
    proof! { crate::operation_order::order_laws(); }
    Some(texts.get(&id)?.visible_len() != 0)
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires valid(texts),
    ensures body(texts, id, r),
))]
pub(super) fn read(texts: &Texts, id: OperationId) -> Option<String> {
    #[cfg(verus_keep_ghost)]
    proof! { crate::operation_order::order_laws(); }
    Some(texts.get(&id)?.text())
}
