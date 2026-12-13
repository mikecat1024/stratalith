use super::{DocumentEdit, DocumentOperation, NodeEdit, OperationId};
use std::collections::BTreeSet;
#[cfg(verus_keep_ghost)]
use vstd::{
    prelude::*,
    std_specs::btree::{btree_set_wf, lemma_btree_set_insert_ensures_if_obeys_cmp_concrete_eq},
};

#[cfg(verus_keep_ghost)]
verus! {
pub(crate) open spec fn affects_tree(edit: NodeEdit) -> bool {
    edit is Kind || edit is Place || edit is Remove
}

pub(crate) open spec fn changes_structure(edits: Seq<NodeEdit>) -> bool {
    exists|i: int| 0 <= i < edits.len() && affects_tree(#[trigger] edits[i])
}

pub(crate) open spec fn structural(op: DocumentOperation) -> bool {
    match op.edit {
        DocumentEdit::Patch(edits) => changes_structure(edits@),
        DocumentEdit::SetUndone { .. } => false,
    }
}
}

// Record an applied patch once, even if several edits affect the structure.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires btree_set_wf(old(index)),
    ensures
        btree_set_wf(final(index)),
        final(index)@ == if structural(*op) {
            old(index)@.insert((op.id.sequence, op.id))
        } else { old(index)@ },
))]
pub(crate) fn record(index: &mut BTreeSet<(u64, OperationId)>, op: &DocumentOperation) {
    let DocumentEdit::Patch(edits) = &op.edit else {
        return;
    };
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= edits.len(), op.edit == DocumentEdit::Patch(*edits),
            *index == *old(index), btree_set_wf(index),
            forall|j: int| 0 <= j < i ==> !affects_tree(#[trigger] edits@[j]),
        decreases edits.len() - i,
    ))]
    while i < edits.len() {
        if matches!(&edits[i], NodeEdit::Kind { .. } | NodeEdit::Place { .. } | NodeEdit::Remove(_)) {
            let stamp = (op.id.sequence, op.id);
            let _new = index.insert(stamp);
            #[cfg(verus_keep_ghost)]
            proof! {
                crate::operation_order::order_laws();
                lemma_btree_set_insert_ensures_if_obeys_cmp_concrete_eq(old(index), index, stamp, _new);
                assert(affects_tree(edits@[i as int]));
                assert(changes_structure(edits@));
            }
            return;
        }
        i += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! { assert(!changes_structure(edits@)); }
}
