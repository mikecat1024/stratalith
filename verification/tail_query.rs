use crate::attachment::forest;
use crate::element::{ElementId, OperationId, TextEdit, TextOperation, expand, valid};
use crate::first_success::inserted;
use crate::registration::fresh;
use crate::reindex::{self, representable};
use crate::run::Run;
use crate::scalar_text::text;
use crate::tail_index::{cached, entries};
use crate::tail_request::{anchor, nonempty, visible_last};
use crate::undo::UndoneGroups;
use crate::visible::{length, represents};
use std::collections::BTreeMap;
use vstd::{prelude::*, std_specs::btree::btree_map_wf};

verus! {
type Groups = UndoneGroups<OperationId, (u64, OperationId)>;
type Tree = BTreeMap<ElementId, Run>;

pub(crate) fn read(runs: &Tree, roots: &[ElementId], groups: &Groups)
    -> (out: (String, Vec<(ElementId, usize)>))
    requires btree_map_wf(runs), forest(runs@, roots@), groups.well_formed(),
        representable(runs@, roots@, groups), visible_last(runs@, roots@, groups),
    ensures cached(runs@, roots@, groups, out.1@), out.0@ == text(runs@, roots@, groups),
        0 < out.0@.len() == length(out.1@),
{
    let mut order = Vec::new();
    reindex::head(runs, roots, &mut order, groups);
    proof {
        entries(runs@, roots@, groups, order@);
        nonempty(runs@, roots@, groups, order@);
        crate::scalar_index::exact(runs@, roots@, groups);
        crate::scalar_render::exact(runs@, roots@, groups, order@);
    }
    (reindex::head_text(runs, &order), order)
}

// Consume the actual anchor and deletion list prepared for the end position.
pub(crate) fn apply(
    runs: &mut Tree, roots: &mut Vec<ElementId>, groups: &Groups, mut order: Vec<(ElementId, usize)>,
    op: &TextOperation,
) -> (out: String)
    requires btree_map_wf(old(runs)), forest(old(runs)@, old(roots)@), groups.well_formed(),
        cached(old(runs)@, old(roots)@, groups, order@), visible_last(old(runs)@, old(roots)@, groups),
        fresh(old(runs)@, op.id), 0 < inserted(*op).len() <= u32::MAX as int + 1,
        !groups.inactive(op.id) ==> length(order@) + inserted(*op).len() <= usize::MAX,
        match op.edit {
            TextEdit::Replace { insert_after, deletes, .. } => {
                &&& insert_after.is_some() && represents(order@, length(order@) - 1, insert_after.unwrap())
                &&& valid(deletes@) && expand(deletes@).len() == 0
            },
            _ => false,
        },
    ensures btree_map_wf(final(runs)), forest(final(runs)@, final(roots)@),
        representable(final(runs)@, final(roots)@, groups),
        out@ == text(final(runs)@, final(roots)@, groups),
        out@ == text(old(runs)@, old(roots)@, groups)
            + if groups.inactive(op.id) { seq![] } else { inserted(*op) },
{
    proof {
        if let TextEdit::Replace { insert_after, deletes, .. } = &op.edit {
            anchor(runs@, roots@, groups, order@, *insert_after, deletes@);
        }
    }
    crate::tail_history::step(runs, roots, groups, &mut order, op);
    proof {
        entries(runs@, roots@, groups, order@);
        crate::scalar_render::exact(runs@, roots@, groups, order@);
    }
    reindex::head_text(runs, &order)
}
}
