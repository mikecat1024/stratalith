use crate::admission::ApplyError;
use crate::admission_check::{accepted, validate};
use crate::admission_lookup::lookup;
use crate::admission_spans::{endpoints, last};
use crate::attachment::forest;
use crate::element::{ElementId, OperationId, TextEdit, expand, valid};
use crate::record_index;
use crate::registration::covered;
use crate::reindex::{current, representable};
use crate::replica_lookup::at;
use crate::replica_offsets::{Show, count};
use crate::replica_population::length;
use crate::replica_walk::keys;
use crate::run::Run;
use crate::run_map::{Runs, owner};
use crate::undo::UndoneGroups;
use std::collections::BTreeMap;
use std::ops::Range;
use vstd::{prelude::*, std_specs::btree::btree_map_wf};

verus! {
type Tree = BTreeMap<ElementId, Run>;
type Entry = Option<(ElementId, usize)>;

proof fn existing(m: Runs, all: Seq<ElementId>, show: Show, pos: int, id: ElementId)
    requires at(m, all, show, pos, id),
    ensures covered(m, id),
{
    let i = choose|i: int| 0 <= i < all.len() && show(all[i]) && #[trigger] owner(m, all[i], id)
        && pos == count(m, all, show, i) + id.character - all[i].character;
    assert(owner(m, all[i], id));
}

// A current-revision request names only IDs in the same forest, independently
// of which operation IDs the history index already knows.
pub(crate) fn prepared<R, F: Fn(&Tree, ElementId) -> Entry + Copy>(
    runs: &Tree, roots: &[ElementId], groups: &UndoneGroups<OperationId, (u64, OperationId)>,
    index: &BTreeMap<OperationId, usize>, records: &[R], read: F,
    op: OperationId, range: Range<usize>, input: String,
) -> (out: Option<(TextEdit, Result<Option<ElementId>, ApplyError>)>)
    requires
        btree_map_wf(runs), forest(runs@, roots@), groups.well_formed(),
        representable(runs@, roots@, groups), lookup(read),
        record_index::valid(index, records.len() as int),
    ensures
        out.is_some() == (range.start <= range.end <= length(runs@, roots@, groups)),
        out.is_some() ==> match out.unwrap().0 {
            TextEdit::Replace { insert_after, deletes, text } => {
                let result = out.unwrap().1;
                let ids = expand(deletes@);
                &&& text == input
                &&& insert_after.is_some() == (range.start > 0)
                &&& insert_after.is_some() ==> covered(runs@, insert_after.unwrap())
                    && at(runs@, keys(runs@, roots@), current(runs@, groups), range.start - 1, insert_after.unwrap())
                    && !ids.contains(insert_after.unwrap())
                &&& valid(deletes@)
                &&& forall|i: int| 0 <= i < deletes.len() ==>
                    covered(runs@, (#[trigger] deletes@[i]).first) && covered(runs@, last(deletes@[i]))
                &&& ids.len() == range.end - range.start && ids.no_duplicates()
                &&& forall|i: int| 0 <= i < ids.len() ==> covered(runs@, #[trigger] ids[i])
                    && at(runs@, keys(runs@, roots@), current(runs@, groups), range.start + i, ids[i])
                &&& result.is_ok() == (input@.len() <= u32::MAX as int + 1)
                &&& result.is_ok() ==> result.unwrap() == if input@.len() == 0 { None } else { insert_after }
                &&& input@.len() > u32::MAX as int + 1 ==> result == Err(ApplyError::TooManyCharacters)
            },
            _ => false,
        },
{
    let start = range.start;
    let (_, request) = crate::replica_queries::query(runs, roots, groups, start, range, input);
    let edit = request?;
    let TextEdit::Replace { insert_after, deletes, text } = &edit else {
        proof { assert(false); }
        return None;
    };
    proof {
        let all = keys(runs@, roots@);
        let show = current(runs@, groups);
        if let Some(id) = *insert_after {
            existing(runs@, all, show, start - 1, id);
        }
        let ids = expand(deletes@);
        assert forall|i: int| 0 <= i < ids.len() implies covered(runs@, #[trigger] ids[i]) by {
            existing(runs@, all, show, start + i, ids[i]);
        }
        endpoints(runs@, deletes@);
        assert(accepted(runs@, *insert_after, deletes@, text@.len()) == (text@.len() <= u32::MAX as int + 1));
    }
    let result = validate(runs, index, records, read, op, *insert_after, deletes, text);
    Some((edit, result))
}
}
