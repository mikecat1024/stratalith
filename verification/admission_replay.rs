use crate::admission_lookup::{agreement, lookup};
use crate::admission_plan::{accepts, bound, corresponds, forecast, planned};
use crate::admission_record::references;
use crate::admission_tail::{applied, attempt, last};
use crate::attachment::{forest, site};
use crate::element::{ElementId, OperationId, TextEdit, TextOperation};
use crate::first_success::{anchor, inserted};
use crate::record_index;
use crate::registration_history::causal;
use crate::run::Run;
use crate::run_map::Runs;
use crate::scalar_text::text;
use crate::tail_index::{cached, entries};
use crate::tail_record::Order;
use crate::tail_walk::parent;
use crate::undo::UndoneGroups;
use crate::visible::length;
use std::collections::BTreeMap;
use vstd::{prelude::*, std_specs::btree::btree_map_wf};

verus! {
type Tree = BTreeMap<ElementId, Run>;
type Entry = Option<(ElementId, usize)>;
type Groups = UndoneGroups<OperationId, (u64, OperationId)>;

proof fn empty(groups: &Groups)
    ensures ({
        let m = Runs::empty();
        &&& forest(m, seq![])
        &&& cached(m, seq![], groups, seq![])
        &&& site(m, None, parent(m, seq![]))
        &&& text(m, seq![], groups) == seq![]
    }),
{
    let m = Runs::empty();
    crate::attachment_rank::empty();
    crate::replica_walk::complete(m, seq![]);
    crate::scalar_render::exact(m, seq![], groups, seq![]);
}

proof fn prepare(
    m: Runs, roots: Seq<ElementId>, order: Order, index: Map<OperationId, usize>,
    ops: Seq<&TextOperation>, groups: &Groups, i: int, op: &TextOperation,
)
    requires forest(m, roots), cached(m, roots, groups, order),
        planned(ops, groups), 0 <= i < ops.len(), op == ops[i],
        forecast(ops, groups, ops.len() as int).2.len() <= usize::MAX,
        agreement(m, forecast(ops, groups, i).0, index),
        site(m, forecast(ops, groups, i).1, parent(m, roots)),
        text(m, roots, groups) == forecast(ops, groups, i).2,
    ensures op.edit is Replace,
        accepts(forecast(ops, groups, i).0, *op) == (!index.contains_key(op.id) && references(m, *op)),
        !index.contains_key(op.id) && references(m, *op) ==> {
            &&& inserted(*op).len() > 0
            &&& match op.edit { TextEdit::Replace { deletes, .. } => deletes@.len() == 0, _ => false }
            &&& site(m, anchor(*op), parent(m, roots))
            &&& !groups.inactive(op.id) ==> length(order) + inserted(*op).len() <= usize::MAX
        },
{
    let prior = forecast(ops, groups, i);
    corresponds(m, prior.0, index, *op);
    if accepts(prior.0, *op) && !groups.inactive(op.id) {
        crate::scalar_index::exact(m, roots, groups);
        assert(length(order) == prior.2.len());
        assert(forecast(ops, groups, i + 1).2 == prior.2 + inserted(*op));
        bound(ops, groups, i + 1, ops.len() as int);
    }
}

proof fn advance(ops: Seq<&TextOperation>, groups: &Groups, i: int, op: &TextOperation, accepted: bool)
    requires 0 <= i < ops.len(), op == ops[i], accepted == accepts(forecast(ops, groups, i).0, *op),
        accepted ==> inserted(*op).len() > 0,
    ensures ({
        let prior = forecast(ops, groups, i);
        let next = forecast(ops, groups, i + 1);
        if accepted {
            &&& next.0 == prior.0.insert(op.id, *op)
            &&& next.1 == last(*op)
            &&& next.2 == prior.2 + if groups.inactive(op.id) { seq![] } else { inserted(*op) }
            &&& next.3 == prior.3.push(op)
        } else { next == prior }
    }),
{
    hide(accepts);
    let prior = forecast(ops, groups, i);
    assert(prior.2 + seq![] =~= prior.2);
}

// The input may include failed attempts, retries, duplicates and conflicts.
// Neither a success flag nor a list of admitted records is supplied.
fn replay<'a, F: Fn(&Tree, ElementId) -> Entry + Copy>(
    ops: &[&'a TextOperation], groups: &Groups, read: F,
) -> (out: (Vec<&'a TextOperation>, String))
    requires groups.well_formed(), lookup(read), planned(ops@, groups),
        forecast(ops@, groups, ops.len() as int).2.len() <= usize::MAX,
    ensures out.0@ == forecast(ops@, groups, ops.len() as int).3,
        out.1@ == forecast(ops@, groups, ops.len() as int).2,
{
    hide(forest);
    hide(cached);
    hide(planned);
    hide(accepts);
    hide(references);
    hide(text);
    hide(site);
    let mut runs = Tree::new();
    let mut roots = Vec::<ElementId>::new();
    let mut order = Vec::<(ElementId, usize)>::new();
    let mut index = BTreeMap::<OperationId, usize>::new();
    let mut records = Vec::<&TextOperation>::new();
    proof {
        crate::operation_order::order_laws();
        empty(groups);
        assert(roots@ =~= seq![]);
        assert(order@ =~= seq![]);
        assert(records@ =~= seq![]);
        assert forall|id: ElementId| !crate::registration::covered(runs@, id) by {
            if crate::registration::covered(runs@, id) {
                let k = choose|k: ElementId| #[trigger] crate::run_map::owner(runs@, k, id);
                assert(false);
            }
        }
    }
    let mut i = 0;
    while i < ops.len()
        invariant i <= ops.len(), groups.well_formed(), lookup(read), planned(ops@, groups),
            forecast(ops@, groups, ops.len() as int).2.len() <= usize::MAX,
            btree_map_wf(&runs), forest(runs@, roots@), cached(runs@, roots@, groups, order@),
            record_index::valid(&index, records.len() as int),
            causal(records@, index@, forecast(ops@, groups, i as int).0),
            agreement(runs@, forecast(ops@, groups, i as int).0, index@),
            site(runs@, forecast(ops@, groups, i as int).1, parent(runs@, roots@)),
            text(runs@, roots@, groups) == forecast(ops@, groups, i as int).2,
            records@ == forecast(ops@, groups, i as int).3,
        decreases ops.len() - i,
    {
        let op = ops[i];
        let ghost prior = forecast(ops@, groups, i as int);
        proof { prepare(runs@, roots@, order@, index@, ops@, groups, i as int, op); }
        let result = attempt(&mut runs, &mut roots, &mut order, groups,
            &mut records, &mut index, read, op, Ghost(prior.0));
        proof {
            assert(applied(result) == accepts(prior.0, *op));
            advance(ops@, groups, i as int, op, applied(result));
        }
        i += 1;
    }
    proof {
        entries(runs@, roots@, groups, order@);
        reveal(cached);
        crate::scalar_render::exact(runs@, roots@, groups, order@);
    }
    (records, crate::reindex::head_text(&runs, &order))
}
}
