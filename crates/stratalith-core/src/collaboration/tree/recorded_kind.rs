use super::{
    NodeKind, OperationId, builtin::{FIRST_TEXT, ROOT_PARAGRAPH}, kind, materialize::Kinds,
};
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, std_specs::btree::*};

#[cfg(verus_keep_ghost)]
verus! {
broadcast use {
    vstd::std_specs::btree::lemma_btree_map_insert_ensures_if_obeys_cmp_concrete_eq,
    vstd::std_specs::btree::lemma_btree_map_get_ensures_if_obeys_cmp_concrete_eq,
};
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures btree_map_wf(&r), crate::catalog::initial(r@),
))]
pub(super) fn seeded() -> Kinds {
    let mut kinds = Kinds::new();
    #[cfg(verus_keep_ghost)]
    proof! { crate::operation_order::order_laws(); }
    kinds.insert(ROOT_PARAGRAPH, NodeKind::Paragraph(kind::Paragraph));
    kinds.insert(FIRST_TEXT, NodeKind::Text(kind::Text(String::new())));
    #[cfg(verus_keep_ghost)]
    proof! { assert(kinds@.dom() =~= set![ROOT_PARAGRAPH, FIRST_TEXT]); }
    kinds
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires btree_map_wf(kinds),
    ensures r == if kinds@.contains_key(key) { Some(&kinds@[key]) } else { None },
))]
pub(super) fn lookup(kinds: &Kinds, key: OperationId) -> Option<&NodeKind> {
    #[cfg(verus_keep_ghost)]
    proof! { crate::operation_order::order_laws(); }
    kinds.get(&key)
}

#[cfg_attr(verus_keep_ghost, verus_spec(
    requires btree_map_wf(old(kinds)),
    ensures btree_map_wf(final(kinds)), final(kinds)@ == old(kinds)@.insert(key, *kind),
        crate::kind_comparison::same(final(kinds)@[key], *kind),
))]
pub(super) fn store(kinds: &mut Kinds, key: OperationId, kind: &NodeKind) {
    #[cfg(verus_keep_ghost)]
    proof! {
        crate::operation_order::order_laws();
        crate::kind_comparison::fields(*kind, *kind);
    }
    kinds.insert(key, kind.clone());
}
