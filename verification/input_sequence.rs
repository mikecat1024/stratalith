use crate::{
    Affinity, BlockSpan, Document, Edit, NodeId, TextBlockPosition, command_input::{Intent, Plan},
    forest::forest, input_route::{compose, local, preview, result, routed},
    mixed::{code_node, compose_shape, same_shape}, plain::content, replacement_frame::frame,
    transactions::ready, typing::direct_width, wrap::EditHandler,
};
use vstd::{prelude::*, std_specs::iter::IteratorSpec};

verus! {
type State = (Document, BlockSpan);
type Model = (Seq<char>, BlockSpan);

// None inserts at the current selection. Some supplies a replacement range.
// The last field is the caller's URL classification, irrelevant to literal code.
type Request = (Option<BlockSpan>, String, bool);

spec fn target(selection: BlockSpan, q: Request) -> BlockSpan {
    match q.0 { Some(span) => span, None => selection }
}

spec fn step(m: Model, q: Request) -> Model {
    let t = target(m.1, q);
    let a = t.anchor;
    let b = t.focus;
    let lo = if a.offset < b.offset { a } else { b };
    let hi = if a.offset > b.offset { a } else { b };
    let insert = q.1@;
    if insert.len() == 0 && (q.0.is_none() || a.offset == b.offset) {
        m
    } else {
        let p = TextBlockPosition {
            block: lo.block, offset: (lo.offset + insert.len()) as usize,
            affinity: if insert.len() > 0 { Affinity::Upstream } else { lo.affinity },
        };
        (m.0.take(lo.offset as int) + insert + m.0.skip(hi.offset as int),
            BlockSpan { anchor: p, focus: p })
    }
}

spec fn predict(seed: Model, xs: Seq<Request>, n: int) -> Model
    decreases n,
{
    if n <= 0 { seed } else { step(predict(seed, xs, n-1), xs[n-1]) }
}

spec fn observe(s: State) -> Model {
    (content(s.0, s.1.anchor.block), s.1)
}

// Ranges are coordinates in the predicted scalar text just before each edit.
spec fn fits(block: NodeId, m: Model, q: Request) -> bool {
    let t = target(m.1, q);
    &&& t.anchor.block == block && t.focus.block == block
    &&& t.anchor.offset <= m.0.len() && t.focus.offset <= m.0.len()
}

spec fn admissible(seed: Model, xs: Seq<Request>) -> bool {
    forall|i: int| 0 <= i < xs.len() ==>
        fits(seed.1.anchor.block, predict(seed, xs, i), #[trigger] xs[i])
}

spec fn correct(start: State, m: Model, s: State) -> bool {
    let block = start.1.anchor.block;
    &&& ready(s) && code_node(s.0, block)
    &&& s.1.anchor.block == block && s.1.focus.block == block
    &&& observe(s) == m
    &&& same_shape(start.0, s.0) && frame(start.0, s.0, block)
    &&& s.0.arena.next_id == start.0.arena.next_id
}

spec fn follows(a: State, q: Request, b: State, plan: Plan) -> bool {
    let t = target(a.1, q);
    let intent = if q.0.is_none() { Intent::Insert } else { Intent::Replace };
    &&& result(a, t, q.1, intent, b)
    &&& routed(a, a.1, t, q.1, intent, b, plan)
}

proof fn range(start: State, m: Model, s: State, q: Request)
    requires correct(start, m, s), fits(start.1.anchor.block, m, q),
    ensures local(s.0, target(s.1, q)),
{
    let p = s.1.anchor;
    let d = choose|d: Map<u64, nat>| #[trigger] forest(s.0.arena.nodes@, d);
    direct_width(s.0, Edit::InsertHardBreak(p), p, p.block, d);
    assert(crate::cursor::subtree_width(s.0.arena.nodes@, p.block) == m.0.len());
}

proof fn advance(start: State, m: Model, a: State, q: Request, intent: Intent, b: State)
    requires correct(start, m, a), fits(start.1.anchor.block, m, q),
        (intent is Insert) == q.0.is_none(), result(a, target(a.1, q), q.1, intent, b),
    ensures correct(start, step(m, q), b),
{
    compose_shape(start.0, a.0, b.0);
    compose(start.0, a.0, b.0, start.1.anchor.block);
    assert(observe(b) == step(m, q));
}

// The trace records each preview, including the empty prefix. Publication,
// replica acceptance and undo grouping are outside this composition.
fn run<H: EditHandler>(
    initial: State, requests: Vec<Request>,
) -> (out: (State, Ghost<Seq<State>>, Ghost<Seq<Plan>>))
    requires local(initial.0, initial.1), admissible(observe(initial), requests@),
    ensures
        out.1@.len() == requests@.len()+1, out.1@[0] == initial, out.1@.last() == out.0,
        out.2@.len() == requests@.len(),
        forall|i: int| 0 <= i < requests@.len() ==>
            follows(out.1@[i], requests@[i], out.1@[i+1], #[trigger] out.2@[i]),
        forall|i: int| 0 <= i <= requests@.len() ==>
            correct(initial, predict(observe(initial), requests@, i), #[trigger] out.1@[i]),
{
    let mut current = initial;
    let mut iter = requests.into_iter();
    let ghost seed = observe(initial);
    let ghost mut states = seq![initial];
    let ghost mut plans = Seq::<Plan>::empty();
    let ghost mut n = 0int;
    loop
        invariant
            0 <= n <= requests@.len(), admissible(seed, requests@),
            iter.obeys_prophetic_iter_laws(), iter.remaining() == requests@.skip(n),
            states.len() == n+1, states[0] == initial, states.last() == current,
            correct(initial, predict(seed, requests@, n), current),
            plans.len() == n,
            forall|i: int| 0 <= i < n ==>
                follows(states[i], requests@[i], states[i+1], #[trigger] plans[i]),
            forall|i: int| 0 <= i <= n ==>
                correct(initial, predict(seed, requests@, i), #[trigger] states[i]),
        decreases requests@.len() - n,
    {
        let Some((span, text, url)) = iter.next() else {
            assert(n == requests@.len());
            return (current, Ghost(states), Ghost(plans));
        };
        let selection = current.1;
        let (t, intent) = match span {
            Some(t) => (t, Intent::Replace),
            None => (selection, Intent::Insert),
        };
        let ghost m = predict(seed, requests@, n);
        proof {
            assert((span, text, url) == requests@[n]);
            range(initial, m, current, requests@[n]);
        }
        let (next, plan) = preview::<H>(current, selection, t, text, url, intent);
        proof {
            advance(initial, m, current, requests@[n], intent, next);
            assert(predict(seed, requests@, n+1) == step(m, requests@[n]));
            assert forall|i: int| 0 <= i <= n+1 implies
                correct(initial, predict(seed, requests@, i), #[trigger] states.push(next)[i]) by {
                if i <= n { assert(states.push(next)[i] == states[i]); }
            }
            assert(follows(current, requests@[n], next, plan));
            assert forall|i: int| 0 <= i <= n implies follows(
                states.push(next)[i], requests@[i], states.push(next)[i+1], #[trigger] plans.push(plan)[i],
            ) by {
                if i < n { assert(plans.push(plan)[i] == plans[i]); }
            }
            states = states.push(next);
            plans = plans.push(plan);
            assert(iter.remaining() =~= requests@.skip(n+1));
            n = n+1;
        }
        current = next;
    }
}
}
