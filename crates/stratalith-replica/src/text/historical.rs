use super::element::{OperationId, TextEdit, TextOperation};
use crate::undo::UndoneGroups;
use std::collections::BTreeSet;
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, std_specs::btree::*};

type Groups = UndoneGroups<OperationId, (u64, OperationId)>;

#[cfg(verus_keep_ghost)]
verus! {
pub(super) open spec fn observed(records: Seq<TextOperation>, n: int, id: OperationId) -> bool {
    exists|j: int| 0 <= j < n && (#[trigger] records[j]).id == id && records[j].edit is Replace
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires groups.well_formed(),
    ensures btree_set_wf(&r),
        forall|id: OperationId| #[trigger] r@.contains(id)
            == (!groups.inactive(id) && observed(records@, records.len() as int, id)),
))]
fn active(records: &[TextOperation], groups: &Groups) -> BTreeSet<OperationId> {
    let mut selected = BTreeSet::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= records.len(), groups.well_formed(), btree_set_wf(&selected),
            forall|id: OperationId| #[trigger] selected@.contains(id)
                == (!groups.inactive(id) && observed(records@, i as int, id)),
        decreases records.len() - i,
    ))]
    while i < records.len() {
        let op = &records[i];
        #[cfg(verus_keep_ghost)]
        proof! { crate::operation_order::order_laws(); }
        if matches!(&op.edit, TextEdit::Replace { .. }) && !groups.is_undone(&op.id) {
            #[cfg(verus_keep_ghost)]
            proof_decl! { let ghost prior = selected; }
            let _new = selected.insert(op.id);
            #[cfg(verus_keep_ghost)]
            proof! {
                lemma_btree_set_insert_ensures_if_obeys_cmp_concrete_eq(&prior, &selected, op.id, _new);
            }
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|id: OperationId| #[trigger] selected@.contains(id)
                == (!groups.inactive(id) && observed(records@, i + 1, id)) by {
                if observed(records@, i + 1, id) {
                    let j = choose|j: int| 0 <= j < i + 1 && (#[trigger] records@[j]).id == id
                        && records@[j].edit is Replace;
                    if j < i { assert(observed(records@, i as int, id)); }
                }
                if observed(records@, i as int, id) {
                    let j = choose|j: int| 0 <= j < i && (#[trigger] records@[j]).id == id
                        && records@[j].edit is Replace;
                    assert(observed(records@, i + 1, id));
                }
            }
        }
        i += 1;
    }
    selected
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires btree_set_wf(active),
    ensures r == active@.contains(*id),
))]
fn contains(active: &BTreeSet<OperationId>, id: &OperationId) -> bool {
    let found = active.contains(id);
    #[cfg(verus_keep_ghost)]
    proof! {
        crate::operation_order::order_laws();
        lemma_btree_set_contains_ensures_if_obeys_cmp_concrete_eq(active, id, found);
    }
    found
}

use super::run::Run;
#[cfg(verus_keep_ghost)]
use super::visibility::{enabled, stable};

#[cfg(verus_keep_ghost)]
verus! {
pub(super) open spec fn shown(active: Set<OperationId>, run: Run) -> bool {
    active.contains(run.first.insertion)
        && forall|id: OperationId| #[trigger] run.deletions@.contains(id) ==> !active.contains(id)
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires btree_set_wf(active), btree_set_wf(&run.deletions),
    ensures r == shown(active@, *run),
))]
pub(super) fn visible(active: &BTreeSet<OperationId>, run: &Run) -> bool {
    let lookup = {
        #[cfg_attr(verus_keep_ghost, verus_spec(r =>
            requires btree_set_wf(active),
            ensures r == active@.contains(*id),
        ))]
        |id: &OperationId| -> bool { contains(active, id) }
    };
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|id: OperationId| {
            &&& #[trigger] lookup.requires((&id,))
            &&& enabled(lookup, id) == active@.contains(id)
            &&& forall|v: bool| lookup.ensures((&id,), v) ==> enabled(lookup, id) == v
        } by {
            assert(lookup.ensures((&id,), active@.contains(id)));
        }
        assert(stable(lookup));
    }
    run.visible(lookup)
}

#[cfg(verus_keep_ghost)]
use crate::{undo_agreement::{flags, hidden}, undo_history::consistent};

#[cfg(verus_keep_ghost)]
verus! {
pub(super) open spec fn enabled_at(xs: Seq<TextOperation>, id: OperationId) -> bool {
    observed(xs, xs.len() as int, id) && !hidden(xs, id)
}

pub(super) open spec fn selected(xs: Seq<TextOperation>, ids: Set<OperationId>) -> bool {
    forall|id: OperationId| #[trigger] ids.contains(id) == enabled_at(xs, id)
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires consistent(records@),
    ensures btree_set_wf(&r), selected(records@, r@),
))]
pub(super) fn at(records: &[TextOperation]) -> BTreeSet<OperationId> {
    let groups = super::membership::restore(records);
    #[cfg(verus_keep_ghost)]
    proof! { flags(records@, &groups); }
    active(records, &groups)
}
