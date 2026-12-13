use crate::attachment::forest;
use crate::element::{self, ElementId, ElementSpan, OperationId, TextEdit};
use crate::mark_effect::{effect, sequence, visibility};
use crate::registration::covered;
use crate::{mark_order, mark_path};
use crate::reindex::{current, representable};
use crate::replica_lookup::at;
use crate::replica_offsets::count;
use crate::replica_population::{length, population, size};
use crate::replica_walk::keys;
use crate::run::Run;
use crate::run_map::{Runs, owner};
use crate::undo::UndoneGroups;
use std::collections::BTreeMap;
use std::ops::Range;
use vstd::{prelude::*, std_specs::btree::btree_map_wf};

verus! {
type Groups = UndoneGroups<OperationId, (u64, OperationId)>;

proof fn present(m: Runs, roots: Seq<ElementId>, groups: &Groups, pos: int, id: ElementId)
    requires forest(m, roots), at(m, keys(m, roots), current(m, groups), pos, id),
    ensures population(m, groups).contains(id),
{
    size(m, roots, groups);
    let all = keys(m, roots);
    let show = current(m, groups);
    let i = choose|i: int| 0 <= i < all.len() && show(all[i]) && #[trigger] owner(m, all[i], id)
        && pos == count(m, all, show, i) + id.character - all[i].character;
    assert(owner(m, all[i], id));
}

proof fn membership(a: Runs, b: Runs, roots: Seq<ElementId>, ids: Seq<ElementId>, op: OperationId, groups: &Groups)
    requires forest(a, roots), forest(b, roots), effect(a, b, ids, op),
    ensures population(b, groups) == if groups.inactive(op) { population(a, groups) }
        else { population(a, groups).difference(ids.to_set()) },
{
    size(a, roots, groups);
    size(b, roots, groups);
    let prior = population(a, groups);
    let after = population(b, groups);
    assert forall|id: ElementId| #[trigger] after.contains(id)
        == (prior.contains(id) && (groups.inactive(op) || !ids.contains(id))) by {
        if after.contains(id) {
            let q = choose|q: ElementId| #[trigger] owner(b, q, id) && current(b, groups)(q);
            assert(covered(b, id));
            assert(covered(a, id));
            let k = choose|k: ElementId| #[trigger] owner(a, k, id);
            visibility(a, b, ids, op, groups, k, q, id);
            assert(prior.contains(id));
        } else if prior.contains(id) && (groups.inactive(op) || !ids.contains(id)) {
            let k = choose|k: ElementId| #[trigger] owner(a, k, id) && current(a, groups)(k);
            assert(covered(a, id));
            assert(covered(b, id));
            let q = choose|q: ElementId| #[trigger] owner(b, q, id);
            visibility(a, b, ids, op, groups, k, q, id);
            assert(after.contains(id));
        }
    }
    if groups.inactive(op) { assert(after =~= prior); }
    else { assert(after =~= prior.difference(ids.to_set())); }
}

pub(crate) open spec fn applied(states: Seq<Runs>, a: Runs, roots: Seq<ElementId>, spans: Seq<ElementSpan>, op: OperationId) -> bool {
    &&& states.len() == spans.len() + 1
    &&& states[0] == a && forest(states.last(), roots)
    &&& forall|i: int| 0 <= i < spans.len() ==>
        effect(states[i], states[i+1], element::ids(#[trigger] spans[i]), op)
}

proof fn difference(
    a: Runs, b: Runs, roots: Seq<ElementId>, groups: &Groups, op: OperationId,
    start: int, ids: Seq<ElementId>,
)
    requires forest(a, roots), forest(b, roots), representable(a, roots, groups),
        effect(a, b, ids, op), ids.no_duplicates(),
        forall|i: int| 0 <= i < ids.len() ==> at(a, keys(a, roots), current(a, groups), start+i, #[trigger] ids[i]),
    ensures representable(b, roots, groups),
        length(b, roots, groups) + (if groups.inactive(op) { 0nat } else { ids.len() }) == length(a, roots, groups),
        population(b, groups) == if groups.inactive(op) { population(a, groups) }
            else { population(a, groups).difference(ids.to_set()) },
{
    size(a, roots, groups);
    size(b, roots, groups);
    membership(a, b, roots, ids, op, groups);
    let prior = population(a, groups);
    let targets = ids.to_set();
    assert forall|id: ElementId| #[trigger] targets.contains(id) implies prior.contains(id) by {
        assert(ids.contains(id));
        let i = ids.index_of(id);
        present(a, roots, groups, start+i, ids[i]);
    }
    ids.unique_seq_to_set();
    assert(prior.intersect(targets) =~= targets);
    vstd::set_lib::lemma_set_difference_len(prior, targets);
}

// The request is computed from the original forest. The ghost sequence
// describes any application of its spans with the specified per-span effect.
pub(crate) fn deletion(
    runs: &BTreeMap<ElementId, Run>, roots: &[ElementId], groups: &Groups, range: Range<usize>, input: String,
    Ghost(states): Ghost<Seq<Runs>>, Ghost(op): Ghost<OperationId>,
) -> (out: Option<TextEdit>)
    requires input@.len() == 0, btree_map_wf(runs), forest(runs@, roots@), groups.well_formed(),
        representable(runs@, roots@, groups),
    ensures out.is_some() == (range.start <= range.end <= length(runs@, roots@, groups)),
        out.is_some() ==> match out.unwrap() {
            TextEdit::Replace { insert_after, deletes, text } => {
                let ids = element::expand(deletes@);
                let b = states.last();
                &&& text@.len() == 0
                &&& mark_path::follows(states, runs@, roots@, deletes@, op) ==> {
                    &&& applied(states, runs@, roots@, deletes@, op)
                    &&& mark_order::result(runs@, b, roots@, groups, op, range.start as int, range.end as int)
                }
                &&& applied(states, runs@, roots@, deletes@, op) ==> {
                    &&& representable(b, roots@, groups)
                    &&& length(b, roots@, groups) + (if groups.inactive(op) { 0int }
                        else { range.end - range.start }) == length(runs@, roots@, groups)
                    &&& population(b, groups) == if groups.inactive(op) { population(runs@, groups) }
                        else { population(runs@, groups).difference(ids.to_set()) }
                    &&& insert_after.is_some() ==> population(b, groups).contains(insert_after.unwrap())
                }
            },
            _ => false,
        },
{
    let (_, edit) = crate::replica_queries::query(runs, roots, groups, range.start,
        range.start..range.end, input);
    proof {
        if let Some(TextEdit::Replace { insert_after, deletes, .. }) = &edit {
            if mark_path::follows(states, runs@, roots@, deletes@, op) {
                mark_path::sequence(states, runs@, roots@, deletes@, op);
                assert(applied(states, runs@, roots@, deletes@, op));
            }
            if applied(states, runs@, roots@, deletes@, op) {
                sequence(states, deletes@, op);
                difference(runs@, states.last(), roots@, groups, op, range.start as int, element::expand(deletes@));
                if mark_path::follows(states, runs@, roots@, deletes@, op) {
                    mark_order::deletion(runs@, states.last(), roots@, groups, op,
                        range.start as int, range.end as int, element::expand(deletes@));
                }
                if let Some(id) = *insert_after {
                    present(runs@, roots@, groups, range.start - 1, id);
                }
            }
        }
    }
    edit
}
}
