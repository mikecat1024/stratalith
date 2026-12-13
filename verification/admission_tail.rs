// Compose history admission, validation, attachment and commit. References to
// input records keep the harness independent of cloning and revision handles.
use crate::admission::ApplyError;
use crate::admission_log::{extend, fresh_id};
use crate::admission_lookup::{agreement, lookup};
use crate::admission_record::{classified, exact, inspect, references};
use crate::attachment::{attached, effect, forest, site};
use crate::element::{ElementId, OperationId, TextEdit, TextOperation};
use crate::first_success::{anchor, inserted};
use crate::record_index::{self, Admission};
use crate::registration::covered;
use crate::registration_history::{Log, causal};
use crate::run::Run;
use crate::run_map::Runs;
use crate::scalar_text::text;
use crate::tail_index::cached;
use crate::tail_walk::parent;
use crate::undo::UndoneGroups;
use crate::visible::length;
use std::collections::BTreeMap;
use vstd::{prelude::*, std_specs::btree::btree_map_wf};

verus! {
type Tree = BTreeMap<ElementId, Run>;
type Entry = Option<(ElementId, usize)>;
type Index = BTreeMap<OperationId, usize>;
type Groups = UndoneGroups<OperationId, (u64, OperationId)>;

pub(crate) open spec fn applied(r: Admission<ApplyError>) -> bool {
    match r { Admission::Attempted(out) => out.is_ok(), _ => false }
}

pub(crate) open spec fn last(op: TextOperation) -> Option<ElementId> {
    Some(ElementId { insertion: op.id, character: (inserted(op).len() - 1) as u32 })
}

proof fn appended(
    a: Runs, roots: Seq<ElementId>, b: Runs, out: Seq<ElementId>, op: TextOperation,
)
    requires forest(a, roots), forest(b, out), site(a, anchor(op), parent(a, roots)),
        inserted(op).len() <= u32::MAX as int + 1,
        attached(a, roots, b, out, parent(a, roots), ElementId { insertion: op.id, character: 0 },
            op.timestamp, inserted(op), 0),
    ensures site(b, last(op), parent(b, out)),
        forall|id: ElementId| #[trigger] covered(b, id) == (covered(a, id)
            || (id.insertion == op.id && id.character < inserted(op).len())),
{
    let first = ElementId { insertion: op.id, character: 0 };
    crate::tail_site::last(a, roots, b, out, first, op.timestamp, inserted(op));
    assert(exists|p: usize| #[trigger] attached(a, roots, b, out, parent(a, roots),
        first, op.timestamp, inserted(op), p));
    effect(a, roots, b, out, anchor(op), parent(a, roots), first, op.timestamp, inserted(op));
}

// Only successful fresh replacements must be tail inserts. All other
// attempts are classified without changing the forest or reserving an ID.
pub(crate) fn attempt<'a, F: Fn(&Tree, ElementId) -> Entry + Copy>(
    runs: &mut Tree, roots: &mut Vec<ElementId>, order: &mut Vec<(ElementId, usize)>, groups: &Groups,
    records: &mut Vec<&'a TextOperation>, index: &mut Index, read: F, op: &'a TextOperation,
    Ghost(log): Ghost<Log>,
) -> (r: Admission<ApplyError>)
    requires btree_map_wf(old(runs)), forest(old(runs)@, old(roots)@), groups.well_formed(),
        cached(old(runs)@, old(roots)@, groups, old(order)@), lookup(read),
        record_index::valid(old(index), old(records)@.len() as int),
        causal(old(records)@, old(index)@, log), agreement(old(runs)@, log, old(index)@),
        op.edit is Replace,
        !old(index)@.contains_key(op.id) && references(old(runs)@, *op) ==> {
            &&& inserted(*op).len() > 0
            &&& match op.edit { TextEdit::Replace { deletes, .. } => deletes@.len() == 0, _ => false }
            &&& site(old(runs)@, anchor(*op), parent(old(runs)@, old(roots)@))
            &&& !groups.inactive(op.id) ==> length(old(order)@) + inserted(*op).len() <= usize::MAX
        },
    ensures classified(old(runs)@, old(index)@, old(records)@, *op, r),
        applied(r) == (!old(index)@.contains_key(op.id) && references(old(runs)@, *op)),
        btree_map_wf(final(runs)), forest(final(runs)@, final(roots)@),
        cached(final(runs)@, final(roots)@, groups, final(order)@),
        record_index::valid(final(index), final(records)@.len() as int),
        ({
            let updated = if applied(r) { log.insert(op.id, *op) } else { log };
            &&& causal(final(records)@, final(index)@, updated)
            &&& agreement(final(runs)@, updated, final(index)@)
        }),
        if applied(r) {
            &&& final(records)@ == old(records)@.push(op)
            &&& final(index)@ == old(index)@.insert(op.id, old(records)@.len() as usize)
            &&& site(final(runs)@, last(*op), parent(final(runs)@, final(roots)@))
            &&& text(final(runs)@, final(roots)@, groups) == text(old(runs)@, old(roots)@, groups)
                + if groups.inactive(op.id) { seq![] } else { inserted(*op) }
        } else {
            &&& final(records)@ == old(records)@ && final(index)@ == old(index)@
            &&& final(runs)@ == old(runs)@ && final(roots)@ == old(roots)@ && final(order)@ == old(order)@
        },
{
    hide(causal);
    hide(agreement);
    hide(text);
    hide(cached);
    let _count = records.len();
    let decision = inspect(runs, index, records, read, op);
    proof { exact(runs@, log, index@, *op); }
    if let Admission::Attempted(Ok(())) = decision {
        proof {
            fresh_id(runs@, log, index@, op.id);
            assert(references(runs@, *op));
            assert(anchor(*op).is_some() ==> covered(runs@, anchor(*op).unwrap()));
        }
        crate::tail_history::step(runs, roots, groups, order, op);
        proof {
            appended(old(runs)@, old(roots)@, runs@, roots@, *op);
            extend(records@, index@, log, op, old(runs)@, runs@);
        }
        record_index::commit(index, records, op.id, op);
    }
    decision
}
}
