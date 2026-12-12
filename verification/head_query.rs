use crate::attachment::forest;
use crate::element::{ElementId, OperationId, TextEdit};
use crate::mark_path::follows;
use crate::reindex::{self, representable};
use crate::replica_population::length;
use crate::replica_walk::keys;
use crate::run::Run;
use crate::run_map::Runs;
use crate::scalar_text::text;
use crate::undo::UndoneGroups;
use std::collections::BTreeMap;
use std::ops::Range;
use vstd::{prelude::*, std_specs::btree::btree_map_wf};

verus! {
type Groups = UndoneGroups<OperationId, (u64, OperationId)>;
type Tree = BTreeMap<ElementId, Run>;

pub(crate) fn read(runs: &Tree, roots: &[ElementId], groups: &Groups) -> (out: String)
    requires btree_map_wf(runs), forest(runs@, roots@), groups.well_formed(),
        representable(runs@, roots@, groups),
    ensures out@ == text(runs@, roots@, groups), out@.len() == length(runs@, roots@, groups),
{
    let mut order = Vec::new();
    reindex::head(runs, roots, &mut order, groups);
    proof {
        let all = keys(runs@, roots@);
        assert forall|i: int| 0 <= i < order.len() implies runs@.contains_key((#[trigger] order@[i]).0) by {
            assert(all.to_set().contains(all[i]));
        }
        crate::scalar_render::exact(runs@, roots@, groups, order@);
        crate::scalar_index::exact(runs@, roots@, groups);
    }
    reindex::head_text(runs, &order)
}

// Compare actual renderings. The map sequence witnesses the cuts and
// pointwise range updates for the spans returned by the request.
fn compare(
    before: &Tree, after: &Tree, roots: &[ElementId], groups: &Groups, range: Range<usize>,
    Ghost(states): Ghost<Seq<Runs>>, Ghost(op): Ghost<OperationId>,
) -> (out: (String, Option<TextEdit>, String))
    requires groups.well_formed(), btree_map_wf(before), btree_map_wf(after),
        forest(before@, roots@), forest(after@, roots@),
        representable(before@, roots@, groups), representable(after@, roots@, groups),
        states.len() > 0, states.last() == after@,
    ensures out.1.is_some() == (range.start <= range.end <= out.0@.len()),
        out.1.is_some() ==> match out.1.unwrap() {
            TextEdit::Replace { deletes, text: inserted, .. } => {
                &&& inserted@.len() == 0
                &&& follows(states, before@, roots@, deletes@, op) ==> out.2@ ==
                    if groups.inactive(op) { out.0@ }
                    else { out.0@.take(range.start as int) + out.0@.skip(range.end as int) }
            },
            _ => false,
        },
{
    let original = read(before, roots, groups);
    let edit = crate::mark_query::deletion(before, roots, groups, range.start..range.end,
        String::new(), Ghost(states), Ghost(op));
    let result = read(after, roots, groups);
    (original, edit, result)
}
}
