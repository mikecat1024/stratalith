use crate::{
    BlockSpan, Document, Edit, TextBlockPosition, assigned_prefix,
    deferred_log::compose, dispatch::Transaction, identity::permitted, mutation::member,
    remap::{Change, admissible, mappable}, structural_batch::{batch, lone, remaining},
    structural_positions::{position, selected}, structural_width::{budget, fits, narrow},
    trace::{single_replace, write_result}, tree::same_nodes,
    transactions::{end, resolved_span}, validation::{span_bounds, valid_span}, wrap::{EditHandler, sound}, wrapping::in_bounds,
};
use vstd::{prelude::*, std_specs::iter::IteratorSpec};

verus! {
type State = (Document, BlockSpan);
type Requests = Seq<Vec<Edit>>;
type Log = Seq<Change>;
type Replies = Seq<Option<Log>>;
type Trace = (Seq<State>, Replies);

spec fn valid(s: State) -> bool {
    sound(s.0) && valid_span(s.0, s.1)
}

spec fn located(s: State) -> bool {
    exists|a: crate::NodePosition, f: crate::NodePosition| #[trigger] resolved_span(s, a, f)
}

fn resolve(d: &Document, s: BlockSpan)
    requires valid((*d, s)),
    ensures located((*d, s)),
{
    proof { span_bounds(*d, s); }
    let a = crate::resolve_pair::valid(d, s.anchor);
    let f = crate::resolve_pair::valid(d, s.focus);
    assert(resolved_span((*d, s), a, f));
}

spec fn inputs(xs: Requests) -> bool {
    forall|i: int, j: int| 0 <= i < xs.len() && 0 <= j < xs[i].len() ==>
        member(#[trigger] xs[i]@[j])
}

spec fn reserve(xs: Requests, i: int) -> nat
    decreases xs.len() - i,
{
    if 0 <= i < xs.len() { budget(xs[i]@, 0) + reserve(xs, i+1) } else { 0 }
}

spec fn records(reply: Option<Log>) -> Log {
    match reply { Some(cs) => cs, None => seq![] }
}

spec fn retired(a: Document, b: Document) -> bool {
    &&& a.arena.next_id <= b.arena.next_id
    &&& forall|k: u64| k < a.arena.next_id && !a.arena.nodes@.contains_key(k)
        ==> !#[trigger] b.arena.nodes@.contains_key(k)
}

spec fn step(a: State, b: State, xs: Seq<Edit>, reply: Option<Log>) -> bool {
    &&& batch(a.0, xs)
    &&& retired(a.0, b.0)
    &&& reply.is_none() ==> a == b
    &&& if single_replace(xs) {
        &&& lone(a.0, b.0, xs[0], reply)
        &&& reply matches Some(cs) ==> b.1.anchor == end(cs, a.1.anchor)
            && b.1.focus == end(cs, a.1.focus)
    } else if permitted(a.0, xs) {
        selected(a.0, b.0, xs, a.1, b.1, reply)
    } else { reply.is_none() }
}

spec fn trace(start: State, xs: Requests, t: Trace) -> bool {
    let (states, replies) = t;
    &&& states.len() == replies.len()+1 && replies.len() <= xs.len()
    &&& states[0] == start
    &&& forall|i: int| 0 <= i < states.len() ==> valid(#[trigger] states[i]) && located(states[i])
    &&& forall|i: int| 0 <= i < replies.len() ==>
        step(states[i], states[i+1], xs[i]@, #[trigger] replies[i])
}

proof fn direct(a: Document, b: Document, xs: Seq<Edit>, cs: Log, rest: nat) -> (copy: Document)
    requires batch(a, xs), single_replace(xs), lone(a, b, xs[0], Some(cs)),
        fits(a, budget(xs, 0) + rest),
    ensures retired(a, b), fits(b, rest), sound(copy), same_nodes(a, copy),
        copy.blocks@ == a.blocks@, copy.arena.next_id == a.arena.next_id,
        write_result(copy, b, xs[0], Some(cs)),
{
    let copy = choose|d: Document| sound(d) && same_nodes(a, d)
        && d.blocks@ == a.blocks@ && d.arena.next_id == a.arena.next_id
        && #[trigger] write_result(d, b, xs[0], Some(cs));
    assert(budget(xs, 1) == 0);
    assert(budget(xs, 0) == crate::structural_width::cost(xs[0]));
    crate::structural_width::copied(a, copy, budget(xs, 0) + rest);
    crate::structural_width::written(copy, b, xs[0], cs, rest);
    if let Edit::ReplaceNodeText { node, .. } = xs[0] {
        assert(copy.arena.nodes@.contains_key(node.0));
        assert(b.arena.nodes@.dom() == a.arena.nodes@.dom());
    }
    copy
}

proof fn extend(start: State, xs: Requests, t: Trace, b: State, r: Option<Log>)
    requires trace(start, xs, t), t.1.len() < xs.len(), valid(b), located(b),
        step(t.0.last(), b, xs[t.1.len() as int]@, r),
    ensures trace(start, xs, (t.0.push(b), t.1.push(r))),
{
    hide(step);
    hide(located);
    let states = t.0.push(b);
    let replies = t.1.push(r);
    assert forall|i: int| 0 <= i < replies.len() implies
        step(states[i], states[i+1], xs[i]@, #[trigger] replies[i]) by {
        if i < t.1.len() { assert(step(t.0[i], t.0[i+1], xs[i]@, t.1[i])); }
    }
}

// Reuse the actual transaction entry for every request, including failures.
// Only the proof records a copy of each prefix and the returned changes.
fn run<H: EditHandler>(doc: &mut Document, span: &mut BlockSpan, requests: Vec<Vec<Edit>>)
    -> (t: Ghost<Trace>)
    requires
        valid((*old(doc), *old(span))), inputs(requests@),
        fits(*old(doc), reserve(requests@, 0)),
    ensures
        trace((*old(doc), *old(span)), requests@, t@), t@.1.len() == requests@.len(),
        t@.0.last() == (*final(doc), *final(span)), valid((*final(doc), *final(span))),
        forall|i: int, j: int, p: TextBlockPosition| 0 <= i <= j < t@.0.len() && in_bounds(t@.0[i].0, p)
            ==> #[trigger] transported(t@, i, j, p),
{
    resolve(doc, *span);
    let ghost start = (*doc, *span);
    let ghost mut states = seq![start];
    let ghost mut replies: Replies = seq![];
    let mut iter = requests.into_iter();
    loop
        invariant
            iter.obeys_prophetic_iter_laws(), iter.remaining() == requests@.skip(replies.len() as int),
            iter.remaining().len() + replies.len() == requests@.len(),
            start == (*old(doc), *old(span)), inputs(requests@),
            trace(start, requests@, (states, replies)), states.last() == (*doc, *span),
            valid((*doc, *span)), fits(*doc, reserve(requests@, replies.len() as int)),
        decreases requests@.len() - replies.len(),
    {
        let ghost count = iter.remaining().len();
        let Some(edits) = iter.next() else {
            assert(count == 0);
            proof {
                assert forall|i: int, j: int, p: TextBlockPosition|
                    0 <= i <= j < states.len() && in_bounds(states[i].0, p)
                    implies #[trigger] transported((states, replies), i, j, p) by {
                    transport(start, requests@, (states, replies), i, j, p);
                }
            }
            return Ghost((states, replies));
        };
        let ghost i = replies.len() as int;
        let ghost a = (*doc, *span);
        let ghost rest = reserve(requests@, i+1);
        proof {
            assert(edits == requests@[i]);
            assert(reserve(requests@, i) == budget(edits@, 0) + rest);
            narrow(*doc, reserve(requests@, i), budget(edits@, 0));
            assert forall|j: int| 0 <= j < edits.len() implies member(#[trigger] edits@[j]) by {
                assert(member(requests@[i]@[j]));
            }
            assert(batch(*doc, edits@));
        }
        let result = Transaction::<H>::collect(edits).apply(doc, Some(span));
        resolve(doc, *span);
        proof {
            let b = (*doc, *span);
            let reply = if result.is_ok() { Some(result.unwrap().records()) } else { None };
            if result.is_ok() {
                let cs = result.unwrap().records();
                if single_replace(edits@) {
                    direct(a.0, b.0, edits@, cs, rest);
                } else {
                    assert(selected(a.0, b.0, edits@, a.1, b.1, reply));
                    assigned_prefix::ordinary(a.0, b.0, edits@, cs);
                    remaining(a.0, b.0, edits@, cs, rest);
                }
            } else {
                assert(a == b);
                narrow(a.0, reserve(requests@, i), rest);
            }
            extend(start, requests@, (states, replies), b, reply);
            states = states.push(b);
            replies = replies.push(reply);
            assert(iter.remaining() =~= requests@.skip(i+1));
        }
    }
}
}

verus! {
// A saved position from any revision can be carried through every
// following prefix. Rejected transactions contribute an empty sequence.
spec fn joined(rs: Replies, i: int, j: int) -> Log
    decreases j - i,
{
    if 0 <= i < j <= rs.len() { joined(rs, i, j-1) + records(rs[j-1]) } else { seq![] }
}

spec fn transported(t: Trace, i: int, j: int, p: TextBlockPosition) -> bool {
    let log = joined(t.1, i, j);
    let q = end(log, p);
    &&& admissible(log, p) && mappable(log, p)
    &&& in_bounds(t.0[j].0, q) && q.affinity == p.affinity
    &&& p == t.0[i].1.anchor ==> q == t.0[j].1.anchor
    &&& p == t.0[i].1.focus ==> q == t.0[j].1.focus
    &&& retired(t.0[i].0, t.0[j].0)
}

proof fn transport(start: State, xs: Requests, t: Trace, i: int, j: int, p: TextBlockPosition)
    requires trace(start, xs, t), 0 <= i <= j < t.0.len(), in_bounds(t.0[i].0, p),
    ensures transported(t, i, j, p),
    decreases j - i,
{
    if i < j {
        transport(start, xs, t, i, j-1, p);
        let a = t.0[j-1];
        let b = t.0[j];
        let r = t.1[j-1];
        let prior = joined(t.1, i, j-1);
        let at = end(prior, p);
        let cs = records(r);
        assert(step(a, b, xs[j-1]@, r));
        if r.is_some() {
            if single_replace(xs[j-1]@) {
                assert(crate::mixed::maps(a.0, b.0, cs));
                assert(in_bounds(b.0, end(cs, at)));
            } else {
                position(a.0, xs[j-1]@, b.0, cs, at);
            }
        } else {
            assert(cs.len() == 0);
        }
        compose(prior, cs, p);
        assert(joined(t.1, i, j) == prior + cs);
        assert forall|k: u64| k < t.0[i].0.arena.next_id && !t.0[i].0.arena.nodes@.contains_key(k)
            implies !#[trigger] b.0.arena.nodes@.contains_key(k) by {
            assert(!a.0.arena.nodes@.contains_key(k));
        }
    }
}
}

#[path = "structural_checkpoint.rs"]
mod checkpoint;
