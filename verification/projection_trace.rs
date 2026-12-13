use crate::{
    Document, Edit, EditError, NodeId, OperationId,
    assigned_prefix::bound,
    dispatch::{ChangeSet, Transaction}, operation_order,
    projected::{ProjectedDocument, ProjectionStage, binding_error}, remap::Change,
    reservations::{mapping, plan, stable}, reserved_ids::{covers, valid},
    seed_ids::{bindings, distinct}, structural_batch::{outcome, remaining, shape},
    structural_width::{budget, cost, fits, narrow, usable, written},
    trace::{single_replace, write_result}, wrap::sound,
};
use vstd::{prelude::*, std_specs::{btree::btree_map_wf, iter::IteratorSpec}};

verus! {
type Assignments = Map<OperationId, NodeId>;
type State = (Document, Assignments);
type Reply = Result<Seq<Change>, EditError>;
type Trace = (Seq<State>, Seq<Reply>);
type Batch<F> = (Vec<Edit>, F);
type Projection = ProjectedDocument<OperationId>;

pub(crate) open spec fn state(view: Projection) -> State { (view.document, view.known@) }

pub(crate) open spec fn reply(answer: Result<ChangeSet, EditError>) -> Reply {
    match answer { Ok(cs) => Ok(cs.0@), Err(e) => Err(e) }
}

pub(crate) open spec fn consistent(s: State) -> bool {
    sound(s.0) && bound(s.0, s.1) && valid(s.0.arena.next_id, s.1)
}

pub(crate) open spec fn reserve<F>(requests: Seq<Batch<F>>, i: int) -> nat
    decreases requests.len()-i,
{
    if 0 <= i < requests.len() {
        budget(requests[i].0@, 0) + reserve(requests, i+1)
    } else { 0 }
}

#[verifier::prophetic]
pub(crate) open spec fn inputs<F: Fn(NodeId) -> Option<OperationId>>(requests: Seq<Batch<F>>) -> bool {
    forall|i: int| 0 <= i < requests.len() ==> stable((#[trigger] requests[i]).1)
}

// Reservation checks every edit before handing a batch to the writer.
// Thus the public entry point can also receive unsupported commands.
proof fn admitted(
    next: u64, known: Assignments, keys: spec_fn(NodeId) -> Option<OperationId>,
    xs: Seq<Edit>, n: int,
)
    requires 0 <= n <= xs.len(), plan(next, known, keys, xs, n).is_ok(),
    ensures forall|i: int| 0 <= i < n ==> crate::mutation::member(#[trigger] xs[i]),
    decreases n,
{
    if n > 0 {
        assert(plan(next, known, keys, xs, n-1).is_ok());
        admitted(next, known, keys, xs, n-1);
        assert(crate::mutation::member(xs[n-1]));
    }
}

#[verifier::prophetic]
pub(crate) open spec fn step<F: Fn(NodeId) -> Option<OperationId>>(
    a: State, b: State, request: Batch<F>, answer: Reply,
) -> bool {
    effect(a, b, request.0@, mapping(request.1), answer)
}

pub(crate) open spec fn effect(
    a: State, b: State, xs: Seq<Edit>, keys: spec_fn(NodeId) -> Option<OperationId>, answer: Reply,
) -> bool {
    let next = a.0.arena.next_id;
    let log = match answer { Ok(cs) => Some(cs), Err(_) => None };
    &&& a.1.submap_of(b.1)
    &&& !shape(xs) ==> answer.is_err() && b == a
    // The fast path borrows the live arena. A failed write preserves its
    // map, roots and allocator. A failed staged batch also keeps the owner.
    &&& answer.is_err() ==> {
        &&& b.1 == a.1
        &&& b.0.arena.nodes@ == a.0.arena.nodes@
        &&& b.0.blocks@ == a.0.blocks@
        &&& b.0.arena.next_id == next
        &&& !single_replace(xs) ==> b == a
    }
    &&& single_replace(xs) ==> {
        &&& b.1 == a.1
        &&& plan(next, a.1, keys, xs, xs.len() as int) == Ok(Map::empty())
        &&& write_result(a.0, b.0, xs[0], log)
    }
    &&& match plan(next, a.1, keys, xs, xs.len() as int) {
        Err(e) => answer == Err(binding_error(e)),
        Ok(fresh) => match log {
            None => !single_replace(xs) ==> outcome(a.0, xs, None),
            Some(cs) => {
                &&& !single_replace(xs) ==> outcome(a.0, xs, Some((b.0, cs)))
                &&& b.1 == a.1.union_prefer_right(fresh)
                &&& b.0.arena.next_id == next + fresh.len()
                &&& covers(a.1, fresh, keys, xs, xs.len() as int)
            },
        },
    }
}

#[verifier::prophetic]
pub(crate) open spec fn trace<F: Fn(NodeId) -> Option<OperationId>>(
    start: State, requests: Seq<Batch<F>>, t: Trace,
) -> bool {
    let (states, replies) = t;
    &&& states.len() == replies.len()+1 && replies.len() <= requests.len()
    &&& states[0] == start
    &&& forall|i: int| 0 <= i < states.len() ==> consistent(#[trigger] states[i])
    &&& forall|i: int| 0 <= i < replies.len() ==>
        step(states[i], states[i+1], requests[i], #[trigger] replies[i])
}

proof fn extend<F: Fn(NodeId) -> Option<OperationId>>(
    start: State, requests: Seq<Batch<F>>, t: Trace, b: State, r: Reply,
)
    requires trace(start, requests, t), t.1.len() < requests.len(), consistent(b),
        step(t.0.last(), b, requests[t.1.len() as int], r),
    ensures trace(start, requests, (t.0.push(b), t.1.push(r))),
{
    hide(step);
    let states = t.0.push(b);
    let replies = t.1.push(r);
    assert forall|j: int| 0 <= j < replies.len() implies
        step(states[j], states[j+1], requests[j], #[trigger] replies[j]) by {
        if j < t.1.len() { assert(step(t.0[j], t.0[j+1], requests[j], t.1[j])); }
    }
}

// Both the direct and private paths use the same width reserve and the
// same admission rules, including rejection before the first write.
proof fn prepare<F: Fn(NodeId) -> Option<OperationId>>(
    view: Projection, request: Batch<F>, rest: nat,
)
    requires consistent(state(view)), btree_map_wf(&view.known), stable(request.1),
        fits(view.document, budget(request.0@, 0) + rest),
    ensures view.can_apply(request.0@, request.1),
{
    prepare_effect(view, request.0@, mapping(request.1), rest);
}

pub(crate) proof fn prepare_effect(
    view: Projection, xs: Seq<Edit>, keys: spec_fn(NodeId) -> Option<OperationId>, rest: nat,
)
    requires consistent(state(view)), btree_map_wf(&view.known),
        fits(view.document, budget(xs, 0) + rest),
    ensures view.allowed(xs, keys),
{
    operation_order::order_laws();
    let doc = view.document;
    narrow(doc, budget(xs, 0) + rest, budget(xs, 0));
    if single_replace(xs) {
        assert(budget(xs, 1) == 0);
        assert(budget(xs, 0) == cost(xs[0]));
        usable(doc, xs[0], budget(xs, 0));
    }
    if plan(doc.arena.next_id, view.known@, keys, xs, xs.len() as int).is_ok() {
        admitted(doc.arena.next_id, view.known@, keys, xs, xs.len() as int);
        assert(shape(xs));
        assert(crate::project::supported(doc, xs));
    }
}

proof fn record<F: Fn(NodeId) -> Option<OperationId>>(
    before: Projection, after: Projection, request: Batch<F>, answer: Result<ChangeSet, EditError>, rest: nat,
)
    requires consistent(state(before)), fits(before.document, budget(request.0@, 0) + rest),
        before.applied(after, request.0@, request.1, answer),
    ensures step(state(before), state(after), request, reply(answer)),
        consistent(state(after)), btree_map_wf(&after.known), fits(after.document, rest),
{
    record_effect(before, after, request.0@, mapping(request.1), answer, rest);
}

pub(crate) proof fn record_effect(
    before: Projection, after: Projection, xs: Seq<Edit>, keys: spec_fn(NodeId) -> Option<OperationId>,
    answer: Result<ChangeSet, EditError>, rest: nat,
)
    requires consistent(state(before)), fits(before.document, budget(xs, 0) + rest),
        before.transition(after, xs, keys, answer),
    ensures effect(state(before), state(after), xs, keys, reply(answer)),
        consistent(state(after)), btree_map_wf(&after.known), fits(after.document, rest),
{
    let a = state(before);
    let b = state(after);
    let r = reply(answer);
    if single_replace(xs) {
        reveal_with_fuel(plan, 2);
        assert(plan(a.0.arena.next_id, a.1, keys, xs, 1) == Ok(Map::empty()));
    }
    if plan(a.0.arena.next_id, a.1, keys, xs, xs.len() as int).is_ok() {
        admitted(a.0.arena.next_id, a.1, keys, xs, xs.len() as int);
        assert(shape(xs));
    }
    assert(effect(a, b, xs, keys, r));
    assert(consistent(b));
    if r.is_ok() && single_replace(xs) {
        assert(budget(xs, 1) == 0);
        written(a.0, b.0, xs[0], r.unwrap(), rest);
    } else if r.is_ok() {
        remaining(a.0, b.0, xs, r.unwrap(), rest);
    } else {
        assert(a.0.arena.nodes@ == b.0.arena.nodes@);
        narrow(a.0, budget(xs, 0) + rest, rest);
    }
}

// Construct the projection through the public API and use it for every
// batch. Rejection preserves the revision used for the next request.
pub(crate) fn run<F: Fn(NodeId) -> Option<OperationId>>(
    doc: Document, seed: impl Fn(NodeId) -> Option<OperationId>, requests: Vec<Batch<F>>,
) -> (r: (ProjectedDocument<OperationId>, Ghost<Trace>))
    requires
        sound(doc), stable(seed), distinct(doc, mapping(seed)),
        inputs(requests@), fits(doc, reserve(requests@, 0)),
    ensures ({
        let t = r.1@;
        &&& trace(t.0[0], requests@, t) && t.1.len() == requests@.len()
        &&& t.0[0].0 == doc && bindings(doc, mapping(seed), t.0[0].1)
        &&& t.0.last() == (r.0.document, r.0.known@)
        &&& consistent((r.0.document, r.0.known@)) && btree_map_wf(&r.0.known)
    }),
{
    proof { operation_order::order_laws(); }
    let mut view = ProjectedDocument::<OperationId>::new(doc, seed).unwrap();
    let ghost start = (doc, view.known@);
    let ghost mut states = seq![start];
    let ghost mut answers: Seq<Reply> = seq![];
    let mut iter = requests.into_iter();
    loop
        invariant
            iter.obeys_prophetic_iter_laws(), iter.remaining() == requests@.skip(answers.len() as int),
            iter.remaining().len() + answers.len() == requests@.len(),
            inputs(requests@),
            start.0 == doc, bindings(doc, mapping(seed), start.1),
            trace(start, requests@, (states, answers)), states.last() == (view.document, view.known@),
            consistent((view.document, view.known@)), btree_map_wf(&view.known),
            fits(view.document, reserve(requests@, answers.len() as int)),
        decreases requests@.len()-answers.len(),
    {
        let ghost count = iter.remaining().len();
        let Some((edits, key)) = iter.next() else {
            assert(count == 0);
            assert(answers.len() == requests@.len());
            return (view, Ghost((states, answers)));
        };
        let ghost i = answers.len() as int;
        let ghost before = view;
        let ghost rest = reserve(requests@, i+1);
        proof {
            assert((edits, key) == requests@[i]);
            assert(reserve(requests@, i) == budget(edits@, 0) + rest);
            prepare(view, requests@[i], rest);
        }
        let tx = Transaction::new(edits);
        assert(tx.input() == requests@[i].0@);
        let answer = view.apply(tx, key);
        proof {
            record(before, view, requests@[i], answer, rest);
            extend(start, requests@, (states, answers), state(view), reply(answer));
            states = states.push(state(view));
            answers = answers.push(reply(answer));
            assert(iter.remaining() =~= requests@.skip(i+1));
        }
    }
}
}

verus! {
// A node visible at an earlier revision may disappear. Its historical key
// still names the same number and is the only key that can name it.
pub(crate) proof fn permanent<F: Fn(NodeId) -> Option<OperationId>>(
    start: State, requests: Seq<Batch<F>>, t: Trace, i: int, j: int, key: OperationId,
)
    requires trace(start, requests, t), 0 <= i <= j < t.0.len(), t.0[i].1.contains_key(key),
    ensures
        t.0[j].1.contains_key(key), t.0[j].1[key] == t.0[i].1[key],
        forall|k: OperationId| #[trigger] t.0[j].1.contains_key(k)
            && t.0[j].1[k] == t.0[i].1[key] ==> k == key,
    decreases j-i,
{
    if i < j {
        permanent(start, requests, t, i, j-1, key);
        assert(step(t.0[j-1], t.0[j], requests[j-1], t.1[j-1]));
        assert(t.0[j-1].1.submap_of(t.0[j].1));
    }
    assert(consistent(t.0[j]));
    assert(t.0[j].1.is_injective());
}
}

verus! {
// The failing request belongs to the trace. No request after it runs.
#[verifier::prophetic]
spec fn stopped<F: Fn(NodeId) -> Option<OperationId>>(
    start: State, requests: Seq<Batch<F>>, t: Trace, result: Result<(), EditError>,
) -> bool {
    &&& trace(start, requests, t)
    &&& forall|i: int| 0 <= i < t.1.len() ==>
        (#[trigger] t.1[i]).is_ok() == (i+1 < t.1.len() || result.is_ok())
    &&& match result {
        Ok(()) => t.1.len() == requests.len(),
        Err(error) => t.1.len() > 0 && t.1.last() == Err(error),
    }
}

fn apply_until_error<F: Fn(NodeId) -> Option<OperationId>>(
    stage: &mut ProjectionStage<'_, OperationId>, requests: Vec<Batch<F>>,
) -> (r: (Result<(), EditError>, Ghost<Trace>))
    requires
        consistent(state(old(stage).pending())), btree_map_wf(&old(stage).pending().known),
        inputs(requests@), fits(old(stage).pending().document, reserve(requests@, 0)),
    ensures
        final(stage).initial() == old(stage).initial(),
        final(stage).published() == old(stage).published(),
        stopped(state(old(stage).pending()), requests@, r.1@, r.0),
        r.1@.0.last() == state(final(stage).pending()),
        consistent(state(final(stage).pending())), btree_map_wf(&final(stage).pending().known),
{
    hide(step);
    let ghost start = state(old(stage).pending());
    let ghost mut states = seq![start];
    let ghost mut answers: Seq<Reply> = seq![];
    let mut iter = requests.into_iter();
    loop
        invariant
            stage.initial() == old(stage).initial(), stage.published() == old(stage).published(),
            iter.obeys_prophetic_iter_laws(), iter.remaining() == requests@.skip(answers.len() as int),
            iter.remaining().len() + answers.len() == requests@.len(), inputs(requests@),
            start == state(old(stage).pending()),
            trace(start, requests@, (states, answers)), states.last() == state(stage.pending()),
            forall|i: int| 0 <= i < answers.len() ==> (#[trigger] answers[i]).is_ok(),
            consistent(state(stage.pending())), btree_map_wf(&stage.pending().known),
            fits(stage.pending().document, reserve(requests@, answers.len() as int)),
        decreases requests@.len()-answers.len(),
    {
        let ghost count = iter.remaining().len();
        let Some((edits, key)) = iter.next() else {
            assert(count == 0);
            return (Ok(()), Ghost((states, answers)));
        };
        let ghost i = answers.len() as int;
        let ghost before = stage.pending();
        let ghost rest = reserve(requests@, i+1);
        proof {
            assert((edits, key) == requests@[i]);
            assert(reserve(requests@, i) == budget(edits@, 0) + rest);
            prepare(before, requests@[i], rest);
        }
        let tx = Transaction::new(edits);
        assert(tx.input() == requests@[i].0@);
        let answer = stage.apply(tx, key);
        let view = stage.view();
        proof {
            record(before, *view, requests@[i], answer, rest);
            extend(start, requests@, (states, answers), state(*view), reply(answer));
            states = states.push(state(*view));
            answers = answers.push(reply(answer));
            assert(iter.remaining() =~= requests@.skip(i+1));
        }
        if let Err(error) = answer {
            return (Err(error), Ghost((states, answers)));
        }
    }
}
}

verus! {
spec fn prefix(t: Trace, n: int) -> Trace {
    (t.0.take(n+1), t.1.take(n))
}

proof fn prefixes<F: Fn(NodeId) -> Option<OperationId>>(
    start: State, requests: Seq<Batch<F>>, t: Trace,
)
    requires trace(start, requests, t),
    ensures forall|n: int| 0 <= n <= t.1.len() ==>
        trace(start, requests.take(n), #[trigger] prefix(t, n)),
{
    hide(step);
    hide(consistent);
    assert forall|n: int| 0 <= n <= t.1.len() implies
        trace(start, requests.take(n), #[trigger] prefix(t, n)) by {
        let (states, answers) = prefix(t, n);
        assert forall|i: int| 0 <= i < states.len() implies consistent(#[trigger] states[i]) by {
            assert(consistent(t.0[i]));
        }
        assert forall|i: int| 0 <= i < answers.len() implies
            step(states[i], states[i+1], requests.take(n)[i], #[trigger] answers[i]) by {
            assert(step(t.0[i], t.0[i+1], requests[i], t.1[i]));
        }
    }
}

// The owner can include hidden assignments that cannot be reconstructed
// from live nodes alone. Publish only after every private call succeeds.
fn staged<F: Fn(NodeId) -> Option<OperationId>>(
    owner: &mut Projection, requests: Vec<Batch<F>>,
) -> (r: (Result<(), EditError>, Ghost<(Projection, Trace)>))
    requires
        consistent(state(*old(owner))), btree_map_wf(&old(owner).known),
        inputs(requests@), fits(old(owner).document, reserve(requests@, 0)),
    ensures ({
        let (start, t) = r.1@;
        &&& old(owner).copied(start)
        &&& stopped(state(start), requests@, t, r.0)
        &&& forall|n: int| 0 <= n <= t.1.len() ==>
            trace(state(start), requests@.take(n), #[trigger] prefix(t, n))
        &&& consistent(state(*final(owner))) && btree_map_wf(&final(owner).known)
        &&& if r.0.is_ok() { state(*final(owner)) == t.0.last() }
            else { *final(owner) == *old(owner) }
    }),
{
    proof { operation_order::order_laws(); }
    let mut stage = owner.stage();
    let view = stage.view();
    let ghost start = *view;
    proof {
        crate::structural_width::copied(old(owner).document, start.document, reserve(requests@, 0));
        assert(consistent(state(start)));
    }
    let (result, history) = apply_until_error(&mut stage, requests);
    proof { prefixes(state(start), requests@, history@); }
    if result.is_ok() {
        stage.commit();
    } else {
        stage.discard();
    }
    (result, Ghost((start, history@)))
}
}
