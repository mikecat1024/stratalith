use crate::{
    Document, Edit, EditError, NodeId, NodeMap, OperationId, ProjectedDocument,
    dispatch::ChangeSet, projection_trace::{
        consistent, effect, prepare_effect, record_effect, reply, reserve, state,
    },
    remap::Change, replica_write::{Destination, opened, publish}, structural_width::{budget, fits}, wrap::sound,
};
use vstd::{prelude::*, std_specs::{btree::btree_map_wf, iter::IteratorSpec}};

verus! {
pub(crate) type State = (Document, Map<OperationId, NodeId>);
pub(crate) type Batch = (Vec<Edit>, NodeMap);
pub(crate) type Projection = ProjectedDocument<OperationId>;
pub(crate) type Reply = Result<Seq<Change>, EditError>;
pub(crate) type Trace = (Seq<State>, Seq<Reply>);

pub(crate) open spec fn inputs(requests: Seq<Batch>) -> bool {
    forall|i: int| 0 <= i < requests.len() ==> (#[trigger] requests[i]).1.valid()
}

pub(crate) open spec fn trace(start: State, requests: Seq<Batch>, t: Trace) -> bool {
    let (states, replies) = t;
    &&& states.len() == replies.len()+1 && replies.len() <= requests.len()
    &&& states[0] == start
    &&& forall|i: int| 0 <= i < states.len() ==> consistent(#[trigger] states[i])
    &&& forall|i: int| 0 <= i < replies.len() ==>
        effect(states[i], states[i+1], requests[i].0@, requests[i].1.keys(), #[trigger] replies[i])
}

pub(crate) proof fn extend(start: State, requests: Seq<Batch>, t: Trace, b: State, r: Reply)
    requires trace(start, requests, t), t.1.len() < requests.len(), consistent(b), ({
        let req = requests[t.1.len() as int];
        effect(t.0.last(), b, req.0@, req.1.keys(), r)
    }),
    ensures trace(start, requests, (t.0.push(b), t.1.push(r))),
{
    hide(effect);
    let states = t.0.push(b);
    let replies = t.1.push(r);
    assert forall|i: int| 0 <= i < replies.len() implies
        effect(states[i], states[i+1], requests[i].0@, requests[i].1.keys(), #[trigger] replies[i]) by {
        if i < t.1.len() {
            assert(effect(t.0[i], t.0[i+1], requests[i].0@, requests[i].1.keys(), t.1[i]));
        }
    }
}

pub(crate) open spec fn prefix(t: Trace, n: int) -> Trace {
    (t.0.take(n+1), t.1.take(n))
}

pub(crate) proof fn prefixes(start: State, requests: Seq<Batch>, t: Trace)
    requires trace(start, requests, t),
    ensures forall|n: int| 0 <= n <= t.1.len() ==>
        trace(start, requests.take(n), #[trigger] prefix(t, n)),
{
    hide(effect);
    hide(consistent);
    assert forall|n: int| 0 <= n <= t.1.len() implies
        trace(start, requests.take(n), #[trigger] prefix(t, n)) by {
        let (states, replies) = prefix(t, n);
        let xs = requests.take(n);
        assert forall|i: int| 0 <= i < states.len() implies consistent(#[trigger] states[i]) by {
            assert(consistent(t.0[i]));
        }
        assert forall|i: int| 0 <= i < replies.len() implies
            effect(states[i], states[i+1], xs[i].0@, xs[i].1.keys(), #[trigger] replies[i]) by {
            assert(effect(t.0[i], t.0[i+1], requests[i].0@, requests[i].1.keys(), t.1[i]));
        }
    }
}

// The assignment table includes hidden nodes. Neither a later write nor a
// failed attempt to reuse an ID can redirect an already assigned key.
pub(crate) proof fn permanent(
    start: State, requests: Seq<Batch>, t: Trace, i: int, j: int, key: OperationId,
)
    requires trace(start, requests, t), 0 <= i <= j < t.0.len(), t.0[i].1.contains_key(key),
    ensures t.0[j].1.contains_key(key), t.0[j].1[key] == t.0[i].1[key],
        forall|k: OperationId| #[trigger] t.0[j].1.contains_key(k)
            && t.0[j].1[k] == t.0[i].1[key] ==> k == key,
    decreases j-i,
{
    if i < j {
        permanent(start, requests, t, i, j-1, key);
        assert(effect(t.0[j-1], t.0[j], requests[j-1].0@, requests[j-1].1.keys(), t.1[j-1]));
        assert(t.0[j-1].1.submap_of(t.0[j].1));
    }
    assert(consistent(t.0[j]));
    assert(t.0[j].1.is_injective());
}

// The next request sees the same revision after a failed write. A compound
// caller can instead stop here and discard the whole private destination.
pub(crate) fn write(
    target: &mut Destination<'_>, edits: Vec<Edit>, ids: &NodeMap, Ghost(rest): Ghost<nat>,
) -> (r: Result<ChangeSet, EditError>)
    requires consistent(state(old(target).current())), btree_map_wf(&old(target).current().known),
        ids.valid(), fits(old(target).current().document, budget(edits@, 0)+rest),
    ensures
        final(target).compound() == old(target).compound(),
        final(target).published() == old(target).published(),
        old(target).compound() ==> final(target).owner() == old(target).owner(),
        consistent(state(final(target).current())), btree_map_wf(&final(target).current().known),
        fits(final(target).current().document, rest),
        effect(state(old(target).current()), state(final(target).current()), edits@, ids.keys(), reply(r)),
{
    let ghost before = target.current();
    proof { prepare_effect(before, edits@, ids.keys(), rest); }
    let answer = target.write(edits, ids);
    let view = target.view();
    proof { record_effect(before, *view, edits@, ids.keys(), answer, rest); }
    answer
}

// The direct path cannot roll back an earlier successful write. Its
// callback returns exactly the result of the last (and only) write.
fn single(view: &mut Projection, edits: Vec<Edit>, ids: &NodeMap, Ghost(rest): Ghost<nat>)
    -> (r: Result<ChangeSet, EditError>)
    requires consistent(state(*old(view))), btree_map_wf(&old(view).known),
        ids.valid(), fits(old(view).document, budget(edits@, 0)+rest),
    ensures
        consistent(state(*final(view))), btree_map_wf(&final(view).known),
        fits(final(view).document, rest),
        effect(state(*old(view)), state(*final(view)), edits@, ids.keys(), reply(r)),
{
    hide(effect);
    let callback = |target: &mut Destination<'_>| -> (answer: Result<ChangeSet, EditError>)
        requires
            !old(target).compound(), consistent(state(old(target).current())),
            btree_map_wf(&old(target).current().known), ids.valid(),
            fits(old(target).current().document, budget(edits@, 0)+rest),
        ensures
            !final(target).compound(), final(target).published() == old(target).published(),
            consistent(state(final(target).current())), btree_map_wf(&final(target).current().known),
            fits(final(target).current().document, rest),
            effect(state(old(target).current()), state(final(target).current()),
                edits@, ids.keys(), reply(answer)),
    { write(target, edits, ids, Ghost(rest)) };
    let result = publish(view, false, callback);
    proof {
        let target = choose|t: &mut Destination<'_>| {
            &&& opened(*old(view), false, *t)
            &&& t.published() == *view
            &&& #[trigger] callback.ensures((t,), result)
            &&& *view == if final(t).compound() && result.is_err() {
                final(t).owner()
            } else {
                final(t).current()
            }
        };
        assert(final(target).current() == *view);
    }
    result
}

// Each request is an independent publication. The caller supplies the
// proposed edits and visible map for each batch, including rejected ones.
pub(crate) fn run(doc: Document, seed: &NodeMap, requests: Vec<Batch>, query: OperationId)
    -> (out: (Projection, Option<NodeId>, Ghost<(Projection, Trace)>))
    requires sound(doc), seed.valid(), seed.covers(doc),
        inputs(requests@), fits(doc, reserve(requests@, 0)),
    ensures ({
        let (start, t) = out.2@;
        &&& seed.projected(doc, start)
        &&& trace(state(start), requests@, t) && t.1.len() == requests@.len()
        &&& forall|n: int| 0 <= n <= t.1.len() ==>
            trace(state(start), requests@.take(n), #[trigger] prefix(t, n))
        &&& t.0.last() == state(out.0) && consistent(state(out.0)) && out.0.can_lookup()
        &&& out.1 == out.0.lookup(query)
        &&& forall|i: int| 0 <= i < t.0.len() && #[trigger] t.0[i].1.contains_key(query)
            ==> out.1 == Some(t.0[i].1[query])
    }),
{
    hide(effect);
    let mut view = seed.project(doc).unwrap();
    let ghost start = view;
    let ghost mut t: Trace = (seq![state(view)], seq![]);
    let mut iter = requests.into_iter();
    loop
        invariant
            iter.obeys_prophetic_iter_laws(), iter.remaining() == requests@.skip(t.1.len() as int),
            iter.remaining().len() + t.1.len() == requests@.len(),
            seed.projected(doc, start), inputs(requests@),
            trace(state(start), requests@, t), t.0.last() == state(view),
            consistent(state(view)), btree_map_wf(&view.known),
            fits(view.document, reserve(requests@, t.1.len() as int)),
        decreases requests@.len() - t.1.len(),
    {
        let ghost i = t.1.len() as int;
        let Some((edits, ids)) = iter.next() else {
            proof {
                crate::operation_order::order_laws();
                assert(i == requests@.len());
                prefixes(state(start), requests@, t);
                assert(t.0[i] == state(view));
                assert forall|j: int| 0 <= j < t.0.len() && #[trigger] t.0[j].1.contains_key(query)
                    implies view.lookup(query) == Some(t.0[j].1[query]) by {
                    permanent(state(start), requests@, t, j, i, query);
                }
            }
            let assigned = view.assigned(&query);
            return (view, assigned, Ghost((start, t)));
        };
        let ghost rest = reserve(requests@, i+1);
        proof {
            assert((edits, ids) == requests@[i]);
            assert(reserve(requests@, i) == budget(edits@, 0) + rest);
        }
        let answer = single(&mut view, edits, &ids, Ghost(rest));
        proof {
            extend(state(start), requests@, t, state(view), reply(answer));
            t = (t.0.push(state(view)), t.1.push(reply(answer)));
            assert(iter.remaining() =~= requests@.skip(i+1));
        }
    }
}
}
