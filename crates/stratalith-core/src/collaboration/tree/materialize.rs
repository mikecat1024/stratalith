use super::{NodeKind, OperationId, builtin::CARET_PARAGRAPH, kind};
use std::collections::BTreeMap;
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, std_specs::btree::{
    btree_map_wf, lemma_btree_map_remove_ensures_if_obeys_cmp_concrete_eq,
    lemma_btree_map_insert_ensures_if_obeys_cmp_concrete_eq,
}};

pub(super) type Kinds = BTreeMap<OperationId, NodeKind>;

#[cfg_attr(verus_keep_ghost, verus_spec(
    requires btree_map_wf(old(kinds)),
    ensures btree_map_wf(final(kinds)),
        final(kinds)@ == old(kinds)@.insert(CARET_PARAGRAPH, NodeKind::Paragraph(kind::Paragraph)),
))]
pub(super) fn repair(kinds: &mut Kinds) {
    let _prior = kinds.insert(CARET_PARAGRAPH, NodeKind::Paragraph(kind::Paragraph));
    #[cfg(verus_keep_ghost)]
    proof! {
        crate::operation_order::order_laws();
        lemma_btree_map_insert_ensures_if_obeys_cmp_concrete_eq(
            old(kinds), kinds, CARET_PARAGRAPH, NodeKind::Paragraph(kind::Paragraph), _prior);
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires btree_map_wf(old(kinds)),
    ensures
        btree_map_wf(final(kinds)), final(kinds)@ == old(kinds)@.remove(key),
        r == (if old(kinds)@.contains_key(key) { Some(old(kinds)@[key]) } else { None }),
))]
fn take(kinds: &mut Kinds, key: OperationId) -> Option<NodeKind> {
    let value = kinds.remove(&key);
    #[cfg(verus_keep_ghost)]
    proof! {
        crate::operation_order::order_laws();
        lemma_btree_map_remove_ensures_if_obeys_cmp_concrete_eq(old(kinds), kinds, &key, value);
    }
    value
}

#[cfg(verus_keep_ghost)]
verus! {
pub(crate) open spec fn rendered(k: NodeKind, text: Option<String>) -> NodeKind {
    match text {
        None => k,
        Some(body) => match k {
            NodeKind::Text(_) => NodeKind::Text(kind::Text(body)),
            NodeKind::Code(_) => NodeKind::Code(kind::Code(body)),
            NodeKind::CodeBlock(block) => NodeKind::CodeBlock(kind::CodeBlock {
                language: block.language, code: body,
            }),
            _ => k,
        },
    }
}

#[verifier::prophetic]
pub(crate) open spec fn supplied<F: Fn(OperationId) -> Option<String>>(
    read: F, key: OperationId, k: NodeKind, value: NodeKind,
) -> bool {
    match k {
        NodeKind::Text(_) | NodeKind::Code(_) | NodeKind::CodeBlock(_) =>
            exists|text: Option<String>| #[trigger] read.ensures((key,), text)
                && value == rendered(k, text),
        _ => value == k,
    }
}
}

// No text replica means the recorded body is still current. A replica
// can also supply an empty string, which clears the body.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires btree_map_wf(old(kinds)), read.requires((key,)),
    ensures
        btree_map_wf(final(kinds)), final(kinds)@ == old(kinds)@.remove(key),
        r.is_some() == old(kinds)@.contains_key(key),
        r.is_some() ==> supplied(*read, key, old(kinds)@[key], r.unwrap()),
))]
pub(super) fn next_kind<F: Fn(OperationId) -> Option<String>>(
    kinds: &mut Kinds,
    key: OperationId,
    read: &F,
) -> Option<NodeKind> {
    let mut value = take(kinds, key)?;
    let body = match &mut value {
        NodeKind::CodeBlock(kind::CodeBlock { code, .. }) => code,
        NodeKind::Text(kind::Text(code)) => code,
        NodeKind::Code(kind::Code(code)) => code,
        _ => return Some(value),
    };
    let live = read(key);
    #[cfg(verus_keep_ghost)]
    proof! { assert(read.ensures((key,), live)); }
    if let Some(s) = live {
        *body = s;
    }
    Some(value)
}
