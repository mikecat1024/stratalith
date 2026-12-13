use crate::{
    BlockSpan, Document, Edit, NodeId, TextBlockPosition, dispatch::{ChangeSet, Transaction},
    mixed::{self, allocated, batch_targets, code_batch, code_fits, code_result, exact_result, wraps},
    transactions::same_value, validation::{checkable, span_bounds, valid_span}, wrap::{EditHandler, sound},
    wrapping::{budget, in_bounds},
};
use vstd::{prelude::*, std_specs::iter::IteratorSpec};

verus! {
type State = (Document, BlockSpan);
type Reply<X> = Result<ChangeSet, X>;
type Trace<X> = (Seq<State>, Seq<Reply<X>>);

spec fn valid(s: State) -> bool {
    sound(s.0) && valid_span(s.0, s.1)
}

// A new list consumes two IDs. An existing list can also have been
// created by an earlier wrap in this very transaction.
spec fn accepts(doc: Document, es: Seq<Edit>) -> bool {
    batch_targets(doc, es) && doc.arena.next_id + budget(es, es.len() as int) <= u64::MAX
}

spec fn step<X>(a: State, b: State, es: Seq<Edit>, reply: Reply<X>) -> bool {
    &&& wraps(es)
    &&& b.1 == a.1
    &&& reply.is_ok() == accepts(a.0, es)
    &&& match reply {
        Err(_) => b == a,
        Ok(changes) => {
            &&& changes.records().len() == 0
            &&& b.0.arena.next_id == a.0.arena.next_id + budget(es, es.len() as int)
            &&& code_result(a.0, b.0, es)
            &&& exact_result(a.0, b.0, es, changes.records())
            &&& mixed::maps(a.0, b.0, changes.records())
        },
    }
}

proof fn applicable(a: State, es: Seq<Edit>)
    requires valid(a), wraps(es),
    ensures checkable(a.0, a.1), code_batch(a.0, es), code_fits(a.0, es),
{
    span_bounds(a.0, a.1);
}

// This call also covers an empty transaction, exhausted allocators and
// targets that no longer exist. No IDs are reserved by the harness.
fn apply<H: EditHandler>(doc: &mut Document, span: &mut BlockSpan, tx: Transaction)
    -> (r: Reply<H::Error>)
    requires valid((*old(doc), *old(span))), wraps(tx.edits@),
    ensures valid((*final(doc), *final(span))),
        step((*old(doc), *old(span)), (*final(doc), *final(span)), tx.edits@, r),
{
    hide(code_result);
    hide(exact_result);
    hide(batch_targets);
    hide(code_batch);
    hide(code_fits);
    hide(sound);
    proof { applicable((*doc, *span), tx.edits@); }
    tx.apply_with::<H>(doc, Some(span))
}

spec fn trace<X>(start: State, txs: Seq<Transaction>, t: Trace<X>) -> bool {
    let (states, replies) = t;
    &&& states.len() == replies.len()+1 && replies.len() <= txs.len()
    &&& states[0] == start
    &&& forall|i: int| 0 <= i < states.len() ==> valid(#[trigger] states[i]) && states[i].1 == start.1
    &&& forall|i: int| 0 <= i < replies.len() ==>
        step(states[i], states[i+1], txs[i].edits@, #[trigger] replies[i])
}

proof fn extend<X>(start: State, txs: Seq<Transaction>, t: Trace<X>, b: State, r: Reply<X>)
    requires trace(start, txs, t), t.1.len() < txs.len(), valid(b),
        step(t.0.last(), b, txs[t.1.len() as int].edits@, r),
    ensures trace(start, txs, (t.0.push(b), t.1.push(r))),
{
    let states = t.0.push(b);
    let replies = t.1.push(r);
    assert(t.0.last().1 == start.1);
    assert forall|i: int| 0 <= i < replies.len() implies
        step(states[i], states[i+1], txs[i].edits@, #[trigger] replies[i]) by {
        if i < t.1.len() { assert(step(t.0[i], t.0[i+1], txs[i].edits@, t.1[i])); }
    }
}

proof fn no_splices(v: mixed::Texts, es: Seq<Edit>, n: int)
    requires wraps(es), 0 <= n <= es.len(),
    ensures mixed::code_history(v, es, n).0 == v,
    decreases n,
{
    if n > 0 {
        no_splices(v, es, n-1);
        assert(crate::wrapping::only_wrap(es[n-1]));
        assert(mixed::code_history(v, es, n).0 =~= v);
    }
}

// The mixed contract allows code edits. Specialize it to wrappers to
// recover the complete payload, including every code block's contents.
proof fn payloads(a: Document, b: Document, es: Seq<Edit>, cs: ChangeSet)
    requires wraps(es), code_result(a, b, es), exact_result(a, b, es, cs.records()),
    ensures forall|k: u64| #[trigger] a.arena.nodes@.contains_key(k) ==> same_value(a, b, k),
{
    let v = IMap::new(|id: NodeId| mixed::code_node(a, id), |id: NodeId| crate::plain::content(a, id));
    assert(mixed::seed(a, es, v));
    no_splices(v, es, es.len() as int);
    assert forall|k: u64| #[trigger] a.arena.nodes@.contains_key(k) implies same_value(a, b, k) by {
        assert(mixed::kept(a, b, k));
        if mixed::code_node(a, NodeId(k)) {
            assert(mixed::tracked(a, NodeId(k), v));
            assert(mixed::tracked(b, NodeId(k), v));
        }
    }
}

// Every earlier ID remains live or retired as before. A saved cursor in
// any earlier revision still refers to the same block, offset and affinity.
spec fn preserves(a: Document, b: Document) -> bool {
    &&& allocated(a, b)
    &&& forall|k: u64| #[trigger] a.arena.nodes@.contains_key(k) ==> same_value(a, b, k)
    &&& forall|p: TextBlockPosition| #[trigger] in_bounds(a, p) ==> in_bounds(b, p)
}

proof fn interval<X>(start: State, txs: Seq<Transaction>, t: Trace<X>, i: int, j: int)
    requires trace(start, txs, t), 0 <= i <= j < t.0.len(),
    ensures preserves(t.0[i].0, t.0[j].0),
    decreases j-i,
{
    if i < j {
        interval(start, txs, t, i, j-1);
        let a = t.0[j-1];
        let b = t.0[j];
        let r = t.1[j-1];
        assert(step(a, b, txs[j-1].edits@, r));
        if let Ok(cs) = r {
            mixed::compose_allocated(t.0[i].0, a.0, b.0);
            payloads(a.0, b.0, txs[j-1].edits@, cs);
            assert forall|k: u64| #[trigger] t.0[i].0.arena.nodes@.contains_key(k)
                implies same_value(t.0[i].0, b.0, k) by {
                assert(a.0.arena.nodes@.contains_key(k));
            }
            assert forall|p: TextBlockPosition| #[trigger] in_bounds(t.0[i].0, p)
                implies in_bounds(b.0, p) by {
                assert(in_bounds(a.0, p));
                assert(crate::transactions::end(cs.records(), p) == p);
            }
        }
    }
}

// The real responses and intermediate states are retained only in ghost
// data. A failed batch consumes no IDs and the next request still runs.
fn run<H: EditHandler>(doc: &mut Document, span: &mut BlockSpan, requests: Vec<Transaction>)
    -> (t: Ghost<Trace<H::Error>>)
    requires
        valid((*old(doc), *old(span))),
        forall|i: int| 0 <= i < requests.len() ==> wraps(#[trigger] requests@[i].edits@),
    ensures
        trace((*old(doc), *old(span)), requests@, t@), t@.1.len() == requests.len(),
        t@.0.last() == (*final(doc), *final(span)),
        valid((*final(doc), *final(span))), *final(span) == *old(span),
        forall|i: int, j: int| 0 <= i <= j < t@.0.len() ==>
            #[trigger] preserves(t@.0[i].0, t@.0[j].0),
{
    hide(step);
    hide(preserves);
    let ghost start = (*doc, *span);
    let ghost mut states = seq![start];
    let ghost mut replies: Seq<Reply<H::Error>> = seq![];
    let mut iter = requests.into_iter();
    loop
        invariant
            iter.obeys_prophetic_iter_laws(), iter.remaining() == requests@.skip(replies.len() as int),
            iter.remaining().len() + replies.len() == requests@.len(),
            forall|i: int| 0 <= i < requests.len() ==> wraps(#[trigger] requests@[i].edits@),
            start == (*old(doc), *old(span)), trace(start, requests@, (states, replies)),
            states.last() == (*doc, *span), valid((*doc, *span)),
        decreases requests@.len() - replies.len(),
    {
        let ghost count = iter.remaining().len();
        let Some(tx) = iter.next() else {
            assert(count == 0);
            proof {
                assert forall|i: int, j: int| 0 <= i <= j < states.len() implies
                    #[trigger] preserves(states[i].0, states[j].0) by {
                    interval(start, requests@, (states, replies), i, j);
                }
            }
            return Ghost((states, replies));
        };
        let ghost i = replies.len() as int;
        assert(tx == requests@[i]);
        let result = apply::<H>(doc, span, tx);
        proof {
            extend(start, requests@, (states, replies), (*doc, *span), result);
            states = states.push((*doc, *span));
            replies = replies.push(result);
            assert(iter.remaining() =~= requests@.skip(i+1));
        }
    }
}
}

verus! {
// Preview and commit each consume their transaction. Equal edit sequences
// suffice for agreement even at the boundary of the ID space.
fn preview_agreement<H: EditHandler>(
    doc: &mut Document, span: &mut BlockSpan, preview: Transaction, commit: Transaction,
) -> (results: (Result<(Document, ChangeSet), H::Error>, Reply<H::Error>))
    requires valid((*old(doc), *old(span))), wraps(commit.edits@), preview.edits@ == commit.edits@,
    ensures
        step((*old(doc), *old(span)), (*final(doc), *final(span)), commit.edits@, results.1),
        results.0.is_ok() == accepts(*old(doc), commit.edits@),
        results.0.is_ok() == results.1.is_ok(),
        results.0.is_ok() ==> crate::transactions::same_document(results.0.unwrap().0, *final(doc))
            && results.0.unwrap().1.records() == results.1.unwrap().records(),
{
    hide(crate::transactions::same_document);
    hide(code_result);
    hide(exact_result);
    hide(batch_targets);
    hide(code_batch);
    hide(code_fits);
    hide(sound);
    proof { applicable((*doc, *span), commit.edits@); }
    let staged = preview.stage_with::<H>(doc);
    let result = apply::<H>(doc, span, commit);
    proof {
        if staged.is_ok() {
            assert(result.is_ok());
            let (proposed, changes) = staged.unwrap();
            crate::transactions::direct_agreement(*old(doc), proposed, *doc, commit.edits@,
                changes.records(), result.unwrap().records());
        }
    }
    (staged, result)
}
}
