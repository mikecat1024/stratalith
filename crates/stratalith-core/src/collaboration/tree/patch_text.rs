use super::{ApplyError, ApplyOutcome, NodeEdit, OperationId, TextOperation, TextReplica};
#[cfg(verus_keep_ghost)]
use crate::{first, first_history, first_patch, first_run, undo_live};
use std::collections::BTreeMap;
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, std_specs::btree::*};

#[cfg(verus_keep_ghost)]
verus! {
broadcast use vstd::std_specs::btree::lemma_btree_map_get_mut_ensures_if_obeys_cmp_concrete_eq;

pub(crate) open spec fn filled(
    texts: Map<OperationId, TextReplica>, id: OperationId, node: OperationId, body: Seq<char>,
) -> bool {
    let t = &texts[node];
    let log = &t.history;
    let u = &t.state.union;
    &&& texts.dom() == set![node]
    &&& undo_live::ready(log, &t.state)
    &&& log.index() == Map::empty().insert(id, 0)
    &&& log.entries().len() == 1
    &&& log.entries()[0].id == id && log.entries()[0].timestamp == id.sequence
    &&& first_history::insert(log.entries()[0], body)
    &&& forall|k: OperationId| #[trigger] t.state.undone_groups.latest(k) == None
    &&& first_run::seeded(u.runs@, u.roots@, id, id.sequence, body)
}
}

// The first insertion can occur anywhere among the structural edits.
// Publish the new replica only after it has accepted its first operation.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires btree_map_wf(old(texts)), old(texts)@ == Map::empty(),
        exists|node: OperationId, body: Seq<char>| #[trigger] first_patch::one(edits@, node, body)
            && 0 < body.len() <= u32::MAX as int + 1,
    ensures r == Ok(()), btree_map_wf(final(texts)),
        forall|node: OperationId, body: Seq<char>| #[trigger] first_patch::one(edits@, node, body)
            && 0 < body.len() <= u32::MAX as int + 1 ==> filled(final(texts)@, id, node, body),
))]
pub(super) fn apply<F: Fn(&mut TextReplica, &TextOperation) -> Result<ApplyOutcome, ApplyError>>(
    texts: &mut BTreeMap<OperationId, TextReplica>,
    id: OperationId,
    edits: &[NodeEdit],
    existing: F,
) -> Result<(), ApplyError> {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost (key, body) = choose|node: OperationId, body: Seq<char>|
            #[trigger] first_patch::one(edits@, node, body) && 0 < body.len() <= u32::MAX as int + 1;
        let ghost pos = choose|i: int| #[trigger] first_patch::at(edits@, i, key, body);
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= edits.len(), btree_map_wf(texts),
            first_patch::at(edits@, pos, key, body),
            0 < body.len() <= u32::MAX as int + 1,
            i <= pos ==> texts@ == Map::empty(),
            i > pos ==> filled(texts@, id, key, body),
        decreases edits.len() - i,
    ))]
    while i < edits.len() {
        if let NodeEdit::Text { node, edit } = &edits[i] {
            let op = TextOperation {
                id,
                timestamp: id.sequence,
                edit: edit.clone(),
            };
            #[cfg(verus_keep_ghost)]
            proof! {
                crate::operation_order::order_laws();
                assert(pos == i);
                assert(texts@ == Map::empty());
                assert(first_history::insert(op, body));
            }
            if let Some(current) = texts.get_mut(node) {
                existing(current, &op)?;
            } else {
                let result = TextReplica::from_first(&op);
                #[cfg(verus_keep_ghost)]
                proof! { first::expose(op, result, body); }
                let replica = result?;
                #[cfg(verus_keep_ghost)]
                proof_decl! { let ghost prior = *texts; }
                let _old = texts.insert(*node, replica);
                #[cfg(verus_keep_ghost)]
                proof! {
                    lemma_btree_map_insert_ensures_if_obeys_cmp_concrete_eq(
                        &prior, texts, *node, replica, _old);
                    assert(texts@.dom() =~= set![key]);
                    assert(filled(texts@, id, key, body));
                }
            }
        }
        i += 1;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|node: OperationId, text: Seq<char>| #[trigger] first_patch::one(edits@, node, text)
            implies node == key && text == body by {
            let j = choose|j: int| #[trigger] first_patch::at(edits@, j, node, text);
            assert(edits@[j] is Text);
            assert(j == pos);
        }
    }
    Ok(())
}
