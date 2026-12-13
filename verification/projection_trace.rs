use crate::{
    Document, Edit, EditError, NodeId, OperationId,
    assigned_prefix::bound,
    dispatch::Transaction, operation_order, projected::{ProjectedDocument, binding_error}, remap::Change,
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
    let xs = request.0@;
    let keys = mapping(request.1);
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
        let ghost a = (view.document, view.known@);
        let ghost rest = reserve(requests@, i+1);
        proof {
            operation_order::order_laws();
            assert((edits, key) == requests@[i]);
            assert(reserve(requests@, i) == budget(edits@, 0) + rest);
            narrow(view.document, reserve(requests@, i), budget(edits@, 0));
            if single_replace(edits@) {
                assert(budget(edits@, 1) == 0);
                assert(budget(edits@, 0) == cost(edits@[0]));
                usable(view.document, edits@[0], budget(edits@, 0));
                reveal_with_fuel(plan, 2);
                assert(plan(a.0.arena.next_id, a.1, mapping(key), edits@, 1) == Ok(Map::empty()));
            }
            if plan(a.0.arena.next_id, a.1, mapping(key), edits@, edits@.len() as int).is_ok() {
                admitted(a.0.arena.next_id, a.1, mapping(key), edits@, edits@.len() as int);
                assert(shape(edits@));
                assert(crate::project::supported(view.document, edits@));
            }
        }
        let answer = view.apply(Transaction { edits }, key);
        proof {
            let b = (view.document, view.known@);
            let reply = match &answer {
                Ok(cs) => Ok(cs.0@),
                Err(e) => Err(*e),
            };
            assert(step(a, b, requests@[i], reply));
            assert(consistent(b));
            if reply.is_ok() && single_replace(edits@) {
                written(a.0, b.0, edits@[0], reply.unwrap(), rest);
            } else if reply.is_ok() {
                remaining(a.0, b.0, edits@, reply.unwrap(), rest);
            } else {
                assert(a.0.arena.nodes@ == b.0.arena.nodes@);
                narrow(a.0, reserve(requests@, i), rest);
                assert(fits(view.document, rest));
            }
            extend(start, requests@, (states, answers), b, reply);
            states = states.push(b);
            answers = answers.push(reply);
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
