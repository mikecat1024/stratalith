use super::element::{self, ElementId, OperationId};
use super::run::{self, Run};
use super::visible;
use std::collections::BTreeMap;
#[cfg(verus_keep_ghost)]
use crate::{
    attachment::forest,
    replica_offsets::{self, Show, correct, count},
    replica_walk::{self, keys, state},
    run_map::Runs,
    visibility::{shown, stable},
};
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, std_specs::btree::btree_map_wf};

#[cfg(verus_keep_ghost)]
verus! {
#[verifier::prophetic]
pub(super) open spec fn decisions<F: Fn(&OperationId) -> bool>(m: Runs, active: F) -> Show {
    |key: ElementId| shown(active, m[key])
}

#[verifier::prophetic]
pub(super) open spec fn fits<F: Fn(&OperationId) -> bool>(m: Runs, roots: Seq<ElementId>, active: F) -> bool {
    let all = keys(m, roots);
    count(m, all, decisions(m, active), all.len() as int) <= usize::MAX
}
}

// Visit hidden runs too. Their descendants may still be visible.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires btree_map_wf(runs), forest(runs@, roots@), stable(active),
        fits(runs@, roots@, active),
    ensures ({
        let all = keys(runs@, roots@);
        &&& all.no_duplicates() && all.to_set() == runs@.dom()
        &&& final(order)@.len() == all.len() == runs@.dom().len()
        &&& correct(runs@, all, decisions(runs@, active), final(order)@)
    }),
))]
pub(super) fn rebuild<F: Fn(&OperationId) -> bool + Copy>(
    runs: &BTreeMap<ElementId, Run>, roots: &[ElementId],
    order: &mut Vec<(ElementId, usize)>, active: F,
) {
    order.clear();
    let mut pending = Vec::new();
    element::schedule(&mut pending, roots);
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(pending@ =~= roots@);
        replica_walk::start(runs@, roots@);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            btree_map_wf(runs), forest(runs@, roots@), stable(active),
            fits(runs@, roots@, active),
            state(runs@, roots@, order@.len() as int, pending@),
            correct(runs@, keys(runs@, roots@), decisions(runs@, active), order@),
        decreases runs@.dom().len() - order@.len(),
    ))]
    while !pending.is_empty() {
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost prior = order@; let ghost stack = pending@; }
        #[cfg(verus_keep_ghost)]
        proof! { replica_walk::step(runs@, roots@, prior.len() as int, stack); }
        let key = pending.pop().unwrap();
        let run = run::get(runs, key);
        let visible = run.visible(active);
        #[cfg(verus_keep_ghost)]
        proof! {
            let all = keys(runs@, roots@);
            let show = decisions(runs@, active);
            replica_offsets::room(runs@, all, show, prior.len() as int);
            assert(visible == show(key));
            assert(count(runs@, all, show, prior.len() as int + 1) ==
                visible::length(prior) + if visible { run.len as int } else { 0int });
        }
        visible::append(order, key, run.len, visible);
        element::schedule(&mut pending, &run.children);
        #[cfg(verus_keep_ghost)]
        proof! {
            replica_offsets::extend(runs@, keys(runs@, roots@), decisions(runs@, active), prior, order@);
            assert(pending@ =~= replica_walk::advance(runs@, stack));
        }
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        assert(pending@ =~= seq![]);
        replica_walk::finish(runs@, roots@, order@.len() as int);
    }
}

use crate::undo::UndoneGroups;
type Groups = UndoneGroups<OperationId, (u64, OperationId)>;

#[cfg(verus_keep_ghost)]
verus! {
pub(super) open spec fn current(m: Runs, groups: &Groups) -> Show {
    |k: ElementId| !groups.inactive(m[k].first.insertion)
        && forall|id: OperationId| #[trigger] m[k].deletions@.contains(id) ==> groups.inactive(id)
}

pub(super) open spec fn representable(m: Runs, roots: Seq<ElementId>, groups: &Groups) -> bool {
    let all = keys(m, roots);
    count(m, all, current(m, groups), all.len() as int) <= usize::MAX
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(
    requires btree_map_wf(runs), forest(runs@, roots@), groups.well_formed(),
        representable(runs@, roots@, groups),
    ensures ({
        let all = keys(runs@, roots@);
        &&& all.no_duplicates() && all.to_set() == runs@.dom()
        &&& final(order)@.len() == all.len() == runs@.dom().len()
        &&& correct(runs@, all, current(runs@, groups), final(order)@)
    }),
))]
pub(super) fn head(
    runs: &BTreeMap<ElementId, Run>, roots: &[ElementId],
    order: &mut Vec<(ElementId, usize)>, groups: &Groups,
) {
    let active = {
        #[cfg_attr(verus_keep_ghost, verus_spec(r =>
            requires groups.well_formed(),
            ensures r == !groups.inactive(*id),
        ))]
        |id: &OperationId| -> bool {
            #[cfg(verus_keep_ghost)]
            proof! { crate::operation_order::order_laws(); }
            !groups.is_undone(id)
        }
    };
    #[cfg(verus_keep_ghost)]
    proof! {
        assert forall|id: OperationId| {
            &&& #[trigger] active.requires((&id,))
            &&& crate::visibility::enabled(active, id) == !groups.inactive(id)
            &&& forall|v: bool| active.ensures((&id,), v) ==> crate::visibility::enabled(active, id) == v
        } by {
            assert(active.ensures((&id,), !groups.inactive(id)));
        }
        assert(stable(active));
        assert(decisions(runs@, active) =~= current(runs@, groups));
    }
    rebuild(runs, roots, order, active);
}

#[cfg(verus_keep_ghost)]
verus! {
pub(super) open spec fn rendered(m: Runs, order: Seq<(ElementId, usize)>, n: int) -> Seq<char>
    decreases n,
{
    if n <= 0 { seq![] } else {
        let prior = rendered(m, order, n-1);
        if order[n-1].1 == visible::begin(order, n-1) { prior }
        else { prior + m[order[n-1].0].text@ }
    }
}
}

// At the head, equal consecutive ends mean the entire run is hidden.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires btree_map_wf(runs),
        forall|i: int| 0 <= i < order.len() ==> runs@.contains_key((#[trigger] order@[i]).0),
    ensures r@ == rendered(runs@, order@, order.len() as int),
))]
pub(super) fn head_text(runs: &BTreeMap<ElementId, Run>, order: &[(ElementId, usize)]) -> String {
    let mut text = String::new();
    let mut start = 0;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            btree_map_wf(runs), i <= order.len(), start == visible::begin(order@, i as int),
            text@ == rendered(runs@, order@, i as int),
            forall|j: int| 0 <= j < order.len() ==> runs@.contains_key((#[trigger] order@[j]).0),
        decreases order.len() - i,
    ))]
    while i < order.len() {
        let (key, end) = order[i];
        if end != start {
            text.push_str(run::get(runs, key).text.as_str());
        }
        start = end;
        i += 1;
    }
    text
}
