use super::{
    ApplyError, CARET_PARAGRAPH, FIRST_TEXT, NodeEdit, NodeKind, OperationId, ROOT_PARAGRAPH,
    TextEdit, TextReplica, kind,
};
#[cfg(verus_keep_ghost)]
use crate::first_patch;
use std::collections::{BTreeMap, BTreeSet};
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, std_specs::btree::*};

#[cfg(verus_keep_ghost)]
verus! {
pub(crate) open spec fn canonical(xs: Seq<NodeEdit>, body: Seq<char>) -> bool {
    &&& xs.len() == 3
    &&& xs[0] matches NodeEdit::Place { node, parent: Some(parent), after: None }
        && node == FIRST_TEXT && parent == ROOT_PARAGRAPH
    &&& xs[1] matches NodeEdit::Kind { node, kind: NodeKind::Text(kind::Text(value)) }
        && node == FIRST_TEXT && value@.len() == 0
    &&& first_patch::insertion(xs[2], FIRST_TEXT, body)
}

spec fn built_in(node: OperationId) -> bool {
    node == ROOT_PARAGRAPH || node == FIRST_TEXT || node == CARET_PARAGRAPH
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires !built_in(node) ==> reference.requires((node,)),
    ensures built_in(node) ==> r == Ok(()),
        !built_in(node) ==> reference.ensures((node,), r),
))]
fn check_reference<F: Fn(OperationId) -> Result<(), ApplyError>>(
    node: OperationId,
    reference: &F,
) -> Result<(), ApplyError> {
    if node == ROOT_PARAGRAPH || node == FIRST_TEXT || node == CARET_PARAGRAPH {
        Ok(())
    } else {
        reference(node)
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires target matches Some(t) ==> built_in(t) && t != node,
    ensures r == Ok(()),
))]
fn check_placement<F: Fn(OperationId) -> Result<(), ApplyError>>(
    id: OperationId,
    node: OperationId,
    target: Option<OperationId>,
    reference: &F,
) -> Result<(), ApplyError> {
    if let Some(other) = target {
        check_reference(other, reference)?;
        if other == node {
            return Err(ApplyError::ConflictingOperation(id));
        }
    }
    Ok(())
}

// A canonical first insertion addresses only built-in nodes and creates
// its text replica. It needs no prior references or relocation checks.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires texts@ == Map::empty(), btree_map_wf(texts),
        exists|body: Seq<char>| #[trigger] canonical(edits@, body)
            && 0 < body.len() <= u32::MAX as int + 1,
    ensures r == Ok(()),
))]
pub(super) fn validate<
    F: Fn(OperationId) -> Result<(), ApplyError>,
    G: Fn(&TextReplica, OperationId, &TextEdit) -> Result<(), ApplyError>,
    H: Fn(&NodeEdit) -> Result<(), ApplyError>,
>(
    id: OperationId,
    edits: &[NodeEdit],
    texts: &BTreeMap<OperationId, TextReplica>,
    reference: F,
    existing: G,
    relocate: H,
) -> Result<(), ApplyError> {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost body = choose|body: Seq<char>| #[trigger] canonical(edits@, body)
            && 0 < body.len() <= u32::MAX as int + 1;
    }
    let mut text_nodes = BTreeSet::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= edits.len(), canonical(edits@, body),
            0 < body.len() <= u32::MAX as int + 1,
            texts@ == Map::empty(), btree_map_wf(texts),
            btree_set_wf(&text_nodes), i < 3 ==> text_nodes@ == Set::empty(),
        decreases edits.len() - i,
    ))]
    while i < edits.len() {
        let edit = &edits[i];
        match edit {
            NodeEdit::Kind { node, kind } => {
                check_reference(*node, &reference)?;
                if let NodeKind::Code(kind::Code(value))
                | NodeKind::Text(kind::Text(value))
                | NodeKind::CodeBlock(kind::CodeBlock { code: value, .. }) = kind
                {
                    if !value.is_empty() {
                        return Err(ApplyError::ConflictingOperation(id));
                    }
                }
            }
            NodeEdit::Remove(node) => check_reference(*node, &reference)?,
            NodeEdit::Relocate { from, to, .. } => {
                check_reference(*from, &reference)?;
                check_reference(*to, &reference)?;
                relocate(edit)?;
            }
            NodeEdit::Place { node, parent, after } => {
                check_reference(*node, &reference)?;
                check_placement(id, *node, *parent, &reference)?;
                check_placement(id, *node, *after, &reference)?;
            }
            NodeEdit::Text { node, edit } => {
                check_reference(*node, &reference)?;
                #[cfg(verus_keep_ghost)]
                proof_decl! { let ghost prior = text_nodes; }
                let fresh = text_nodes.insert(*node);
                #[cfg(verus_keep_ghost)]
                proof! {
                    crate::operation_order::order_laws();
                    lemma_btree_set_insert_ensures_if_obeys_cmp_concrete_eq(
                        &prior, &text_nodes, *node, fresh);
                }
                if !fresh {
                    return Err(ApplyError::ConflictingOperation(id));
                }
                let found = texts.get(node);
                #[cfg(verus_keep_ghost)]
                proof! { lemma_btree_map_get_ensures_if_obeys_cmp_concrete_eq(texts, node, found); }
                if let Some(current) = found {
                    existing(current, id, edit)?;
                } else {
                    TextReplica::validate_initial(id, edit)?;
                }
            }
        }
        i += 1;
    }
    Ok(())
}
