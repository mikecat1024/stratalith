use crate::element::{OperationId, TextOperation};
use crate::replica_walk::keys;
use crate::state::{TextState, apply_undo};
use crate::undo_agreement::hidden;
use crate::undo_forecast::{forecast, matches_log, same, start, step};
use crate::undo_live::ready;
use crate::undo_log::{Log, prefix};
use crate::undo_output::{display, exact, membership};
use vstd::prelude::*;

verus! {
// Forecast the retained writes from the input, even when an ID is redelivered
// with a different timestamp, target list, or flag.
#[verifier::spinoff_prover]
pub(crate) fn replay(log: &mut Log, state: &mut TextState, ops: &[TextOperation]) -> (out: String)
    requires ready(old(log), old(state)),
        forall|i: int| 0 <= i < ops.len() ==> (#[trigger] ops@[i]).edit is SetUndone,
    ensures ready(final(log), final(state)), final(state).union.runs == old(state).union.runs,
        final(state).union.roots == old(state).union.roots,
        old(log).entries().len() <= final(log).entries().len(),
        final(log).entries().take(old(log).entries().len() as int) == old(log).entries(),
        ({
            let predicted = forecast(old(log), ops@, ops.len() as int);
            let m = old(state).union.runs@;
            let all = keys(m, old(state).union.roots@);
            &&& matches_log(final(log), predicted)
            &&& forall|id: OperationId| #[trigger] final(state).undone_groups.inactive(id) == hidden(predicted, id)
            &&& out@ == display(m, all, predicted, all.len() as int)
        }),
{
    hide(crate::attachment::forest);
    hide(crate::undo_history::holds);
    hide(forecast);
    hide(matches_log);
    hide(hidden);
    proof {
        start(log, ops@);
        assert(log.entries().take(log.entries().len() as int) =~= log.entries());
    }
    let mut i = 0;
    while i < ops.len()
        invariant i <= ops.len(), ready(log, state),
            state.union.runs == old(state).union.runs, state.union.roots == old(state).union.roots,
            old(log).entries().len() <= log.entries().len(),
            log.entries().take(old(log).entries().len() as int) == old(log).entries(),
            matches_log(log, forecast(old(log), ops@, i as int)),
            forall|j: int| 0 <= j < ops.len() ==> (#[trigger] ops@[j]).edit is SetUndone,
        decreases ops.len() - i,
    {
        let ghost before = *state;
        let ghost prior = *log;
        let decision = apply_undo(log, state, &ops[i]);
        proof {
            step(old(log), ops@, i as int, &prior, log, &before, state, decision);
            let n = old(log).entries().len() as int;
            assert(log.entries().take(n) =~= prior.entries().take(n));
        }
        i += 1;
    }
    let u = &state.union;
    proof {
        let predicted = forecast(old(log), ops@, ops.len() as int);
        let xs = log.entries();
        assert(xs.take(xs.len() as int) =~= xs);
        prefix(log, xs);
        same(log, predicted);
        membership(xs, predicted, &state.undone_groups);
        crate::tail_index::entries(u.runs@, u.roots@, &state.undone_groups, u.order@);
        exact(u.runs@, u.roots@, u.order@, &state.undone_groups, predicted, u.order.len() as int);
    }
    crate::reindex::head_text(&u.runs, &u.order)
}
}
