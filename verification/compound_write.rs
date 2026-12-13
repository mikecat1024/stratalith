use crate::{
    EditError, OperationId, operation_order,
    projection_trace::{consistent, reply, reserve, state},
    replica_write::{Destination, opened, publish},
    structural_width::{budget, copied, fits},
    write_trace::{
        Batch, Projection, Reply, State, Trace, extend, inputs, permanent, prefix, prefixes, trace, write,
    },
};
use vstd::{prelude::*, std_specs::{btree::btree_map_wf, iter::IteratorSpec}};

verus! {
// The candidate trace includes the first rejected request and excludes
// every later request. Its changes remain private until finish.
pub(crate) open spec fn stopped(
    start: State, requests: Seq<Batch>, t: Trace, result: Result<(), EditError>,
) -> bool {
    &&& trace(start, requests, t)
    &&& forall|i: int| 0 <= i < t.1.len() ==>
        (#[trigger] t.1[i]).is_ok() == (i+1 < t.1.len() || result.is_ok())
    &&& match result {
        Ok(()) => t.1.len() == requests.len(),
        Err(error) => t.1.len() > 0 && t.1.last() == Err(error),
    }
}

fn write_until_error(target: &mut Destination<'_>, requests: Vec<Batch>)
    -> (r: (Result<(), EditError>, Ghost<Trace>))
    requires
        old(target).compound(), consistent(state(old(target).current())),
        btree_map_wf(&old(target).current().known), inputs(requests@),
        fits(old(target).current().document, reserve(requests@, 0)),
    ensures
        final(target).compound(), final(target).owner() == old(target).owner(),
        final(target).published() == old(target).published(),
        stopped(state(old(target).current()), requests@, r.1@, r.0),
        r.1@.0.last() == state(final(target).current()),
        consistent(state(final(target).current())), btree_map_wf(&final(target).current().known),
{
    hide(crate::projection_trace::effect);
    let ghost start = state(old(target).current());
    let ghost mut states = seq![start];
    let ghost mut answers: Seq<Reply> = seq![];
    let mut iter = requests.into_iter();
    loop
        invariant
            target.compound(), target.owner() == old(target).owner(),
            target.published() == old(target).published(),
            iter.obeys_prophetic_iter_laws(), iter.remaining() == requests@.skip(answers.len() as int),
            iter.remaining().len() + answers.len() == requests@.len(), inputs(requests@),
            start == state(old(target).current()),
            trace(start, requests@, (states, answers)), states.last() == state(target.current()),
            forall|i: int| 0 <= i < answers.len() ==> (#[trigger] answers[i]).is_ok(),
            consistent(state(target.current())), btree_map_wf(&target.current().known),
            fits(target.current().document, reserve(requests@, answers.len() as int)),
        decreases requests@.len()-answers.len(),
    {
        let ghost count = iter.remaining().len();
        let Some((edits, ids)) = iter.next() else {
            assert(count == 0);
            return (Ok(()), Ghost((states, answers)));
        };
        let ghost i = answers.len() as int;
        let ghost rest = reserve(requests@, i+1);
        proof {
            assert((edits, ids) == requests@[i]);
            assert(ids.valid());
            assert(reserve(requests@, i) == budget(edits@, 0) + rest);
        }
        let answer = write(target, edits, &ids, Ghost(rest));
        proof {
            let after = state(target.current());
            extend(start, requests@, (states, answers), after, reply(answer));
            states = states.push(after);
            answers = answers.push(reply(answer));
            assert(iter.remaining() =~= requests@.skip(i+1));
        }
        if let Err(error) = answer {
            return (Err(error), Ghost((states, answers)));
        }
    }
}

// A failed callback still carries the trace of the discarded candidate.
type History = Ghost<(Projection, Trace)>;
type Attempt = Result<History, (EditError, History)>;

spec fn unpack(out: Attempt) -> (Result<(), EditError>, History) {
    match out {
        Ok(h) => (Ok(()), h),
        Err((error, h)) => (Err(error), h),
    }
}

spec fn completed(start: Projection, end: Projection, xs: Seq<Batch>, out: Attempt) -> bool {
    let (result, history) = unpack(out);
    &&& history@.0 == start
    &&& stopped(state(start), xs, history@.1, result)
    &&& history@.1.0.last() == state(end)
    &&& consistent(state(end)) && btree_map_wf(&end.known)
}

// The owner may already carry assignments for hidden nodes. Failure
// restores the entire owner even if earlier writes reserved fresh IDs.
pub(crate) fn run(view: &mut Projection, requests: Vec<Batch>)
    -> (r: (Result<(), EditError>, Ghost<(Projection, Trace)>))
    requires
        consistent(state(*old(view))), btree_map_wf(&old(view).known),
        inputs(requests@), fits(old(view).document, reserve(requests@, 0)),
    ensures ({
        let (start, t) = r.1@;
        &&& old(view).copied(start)
        &&& stopped(state(start), requests@, t, r.0)
        &&& forall|n: int| 0 <= n <= t.1.len() ==>
            trace(state(start), requests@.take(n), #[trigger] prefix(t, n))
        &&& consistent(state(*final(view))) && final(view).can_stage()
        &&& forall|key: OperationId| #[trigger] old(view).known@.contains_key(key)
            ==> final(view).lookup(key) == Some(old(view).known@[key])
        &&& if r.0.is_ok() { state(*final(view)) == t.0.last() }
            else { *final(view) == *old(view) }
    }),
{
    proof { operation_order::order_laws(); }
    let callback = |target: &mut Destination<'_>| -> (out: Attempt)
        requires
            old(target).compound(), consistent(state(old(target).current())),
            btree_map_wf(&old(target).current().known), inputs(requests@),
            fits(old(target).current().document, reserve(requests@, 0)),
        ensures
            final(target).compound(), final(target).owner() == old(target).owner(),
            final(target).published() == old(target).published(),
            completed(old(target).current(), final(target).current(), requests@, out),
    {
        let ghost start = target.current();
        let (result, history) = write_until_error(target, requests);
        let h = Ghost((start, history@));
        match result { Ok(()) => Ok(h), Err(e) => Err((e, h)) }
    };
    proof {
        assert forall|t: &mut Destination<'_>| opened(*view, true, *t)
            implies #[trigger] callback.requires((t,)) by {
            copied(view.document, t.current().document, reserve(requests@, 0));
            assert(consistent(state(t.current())));
        }
    }
    let result = publish(view, true, callback);
    proof {
        let target = choose|t: &mut Destination<'_>| {
            &&& opened(*old(view), true, *t)
            &&& t.published() == *view
            &&& #[trigger] callback.ensures((t,), result)
            &&& *view == if final(t).compound() && result.is_err() {
                final(t).owner()
            } else {
                final(t).current()
            }
        };
        let start = target.current();
        assert(completed(start, final(target).current(), requests@, result));
        let t = unpack(result).1@.1;
        let n = t.1.len() as int;
        prefixes(state(start), requests@, t);
        assert(t.0[n] == state(final(target).current()));
        assert forall|key: OperationId| #[trigger] old(view).known@.contains_key(key)
            implies view.lookup(key) == Some(old(view).known@[key]) by {
            if result.is_ok() { permanent(state(start), requests@, t, 0, n, key); }
        }
    }
    match result { Ok(h) => (Ok(()), h), Err((e, h)) => (Err(e), h) }
}
}
