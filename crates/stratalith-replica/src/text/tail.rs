use super::element::{self, ElementId, ElementSpan, OperationId, TextOperation};
use super::run::{self, Run};
use crate::undo::UndoneGroups;
use std::collections::BTreeMap;
#[cfg(verus_keep_ghost)]
use crate::{
    attachment::{attached, forest, site},
    registration::fresh,
    scalar_text,
    tail_index::{self, cached},
    tail_record::recorded,
    tail_walk::{self, parent},
    visible::length,
};
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, std_specs::btree::btree_map_wf};

// The last run in traversal order has no children, even when hidden.
// Attaching at its final scalar needs neither a split nor a range scan.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires btree_map_wf(old(runs)), forest(old(runs)@, old(roots)@), groups.well_formed(),
        cached(old(runs)@, old(roots)@, groups, old(order)@),
        deletes.len() == 0 && site(old(runs)@, after, parent(old(runs)@, old(roots)@)) ==> {
            &&& fresh(old(runs)@, op.id)
            &&& text@.len() <= u32::MAX as int + 1
            &&& !groups.inactive(op.id) ==> length(old(order)@) + text@.len() <= usize::MAX
        },
    ensures r == (deletes.len() == 0 && site(old(runs)@, after, parent(old(runs)@, old(roots)@))),
        btree_map_wf(final(runs)), forest(final(runs)@, final(roots)@),
        cached(final(runs)@, final(roots)@, groups, final(order)@),
        !r || text@.len() == 0 ==> final(runs)@ == old(runs)@ && final(roots)@ == old(roots)@
            && final(order)@ == old(order)@,
        r ==> recorded(old(order)@, final(order)@, op.id, Some(!groups.inactive(op.id)),
            text@.len() as int, text@.len() as int),
        r ==> scalar_text::text(final(runs)@, final(roots)@, groups) ==
            scalar_text::text(old(runs)@, old(roots)@, groups) + if groups.inactive(op.id) { seq![] } else { text@ },
        r && text@.len() > 0 ==> attached(old(runs)@, old(roots)@, final(runs)@, final(roots)@,
            parent(old(runs)@, old(roots)@), ElementId { insertion: op.id, character: 0 }, op.timestamp, text@, 0),
))]
pub(super) fn try_append(
    runs: &mut BTreeMap<ElementId, Run>, roots: &mut Vec<ElementId>, order: &mut Vec<(ElementId, usize)>,
    groups: &UndoneGroups<OperationId, (u64, OperationId)>, op: &TextOperation,
    after: Option<ElementId>, deletes: &[ElementSpan], text: &str,
) -> bool {
    let last = if order.is_empty() { None } else { Some(order[order.len() - 1].0) };
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(last == parent(runs@, roots@));
        tail_walk::leaf(runs@, roots@);
    }
    let tail = match last {
        Some(k) => Some((k, run::get(runs, k).len)),
        None => None,
    };
    if !element::extends_tail(tail, after, deletes) {
        return false;
    }
    if text.is_empty() {
        #[cfg(verus_keep_ghost)]
        proof! {
            crate::tail_record::start(order@, op.id, Some(!groups.inactive(op.id)), 0);
            let original = scalar_text::text(runs@, roots@, groups);
            assert(original + text@ =~= original);
            assert(original + seq![] =~= original);
        }
        return true;
    }
    #[cfg(verus_keep_ghost)]
    proof! { crate::operation_order::order_laws(); }
    let shown = !groups.is_undone(&op.id);
    let first = ElementId { insertion: op.id, character: 0 };
    super::attach::attach(runs, roots, last, first, op.timestamp, text, order, Some(shown));
    #[cfg(verus_keep_ghost)]
    proof! {
        let pos = choose|pos: usize| #[trigger] attached(old(runs)@, old(roots)@, runs@, roots@,
            last, first, op.timestamp, text@, pos);
        assert(pos == 0);
        tail_index::extend(old(runs)@, old(roots)@, runs@, roots@, first, op.timestamp, text@,
            old(order)@, order@, groups);
    }
    true
}
