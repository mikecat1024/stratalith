use crate::{
    BlockSpan, Document, Edit, NodeId, dispatch::{ChangeSet, Transaction},
    mixed::{self, allocated, batch_targets, code_batch, code_fits, code_result, exact_result},
    plain, public_targets::{self, supported, tracks},
    transactions::{Log, end, right}, validation::{span_bounds, valid_span},
    wrap::{EditHandler, sound}, wrapping::budget,
};
use vstd::{prelude::*, std_specs::iter::IteratorSpec};

verus! {
type State = (Document, BlockSpan);
type Batches = Seq<Vec<Edit>>;
type Reply<X> = Result<ChangeSet, X>;
type Trace<X> = (Seq<State>, Seq<Reply<X>>);

spec fn valid(s: State) -> bool {
    sound(s.0) && valid_span(s.0, s.1)
}

// Test offsets, destinations and capacity against the actual revision.
// The caller only identifies the class of each batch in the initial tree.
spec fn accepts(doc: Document, es: Seq<Edit>) -> bool {
    plain::valid(doc, es) || (code_fits(doc, es) && batch_targets(doc, es)
        && doc.arena.next_id + budget(es, es.len() as int) <= u64::MAX)
}

spec fn step<X>(a: State, b: State, es: Seq<Edit>, r: Reply<X>) -> bool {
    &&& supported(a.0, es)
    &&& tracks(a.0, b.0)
    &&& allocated(a.0, b.0)
    &&& r.is_ok() == accepts(a.0, es)
    &&& match r {
        Err(_) => b == a,
        Ok(cs) => {
            &&& b.0.arena.next_id == a.0.arena.next_id + budget(es, es.len() as int)
            &&& code_batch(a.0, es) ==> code_result(a.0, b.0, es)
                && exact_result(a.0, b.0, es, cs.records())
            &&& plain::batch(a.0, es) ==> plain::result(a.0, b.0, es)
                && cs.records() == plain::log(es, es.len() as int)
            &&& mixed::maps(a.0, b.0, cs.records())
            &&& crate::commit::mapped(cs.records(), a.1, Ok(b.1))
        },
    }
}

proof fn stable(a: Document, b: Document, es: Seq<Edit>)
    requires sound(a), sound(b), code_batch(a, es) || plain::batch(a, es),
        code_batch(a, es) ==> code_result(a, b, es),
        plain::batch(a, es) ==> plain::result(a, b, es),
        b.arena.next_id == a.arena.next_id + budget(es, es.len() as int),
    ensures tracks(a, b), allocated(a, b),
{
    if plain::batch(a, es) {
        public_targets::after_plain(a, b, es);
        crate::transactions::plain_conditions(a, es, es.len() as int);
        assert(b.arena.nodes@.dom() == a.arena.nodes@.dom());
    } else {
        assert forall|id: NodeId| #[trigger] plain::plain(a, id) implies {
            &&& plain::plain(b, id) && plain::leaf(b, id) == plain::leaf(a, id)
            &&& plain::metadata(a, b, id) && mixed::code_node(a, id) == mixed::code_node(b, id)
        } by {
            crate::plain_targets::after_code(a, b, es, id);
        }
    }
}

proof fn classified(a: Document, es: Seq<Edit>)
    requires supported(a, es),
    ensures code_batch(a, es) || plain::batch(a, es),
        !code_batch(a, es) ==> !code_fits(a, es),
        !plain::batch(a, es) ==> !plain::valid(a, es),
{}

fn apply<H: EditHandler>(doc: &mut Document, span: &mut BlockSpan, edits: Vec<Edit>)
    -> (r: Reply<H::Error>)
    requires valid((*old(doc), *old(span))), supported(*old(doc), edits@),
    ensures valid((*final(doc), *final(span))),
        step((*old(doc), *old(span)), (*final(doc), *final(span)), edits@, r),
{
    hide(supported);
    hide(code_result);
    hide(exact_result);
    hide(batch_targets);
    hide(code_batch);
    hide(code_fits);
    hide(plain::batch);
    hide(plain::valid);
    hide(plain::result);
    hide(sound);
    proof {
        classified(*doc, edits@);
        span_bounds(*doc, *span);
    }
    let result = Transaction::<H>::collect(edits).apply(doc, Some(span));
    proof {
        if result.is_ok() {
            stable(*old(doc), *doc, edits@);
        }
    }
    result
}

spec fn trace<X>(start: State, txs: Batches, t: Trace<X>) -> bool {
    let (states, replies) = t;
    &&& states.len() == replies.len()+1 && replies.len() <= txs.len()
    &&& states[0] == start
    &&& forall|i: int| 0 <= i < states.len() ==> valid(#[trigger] states[i]) && tracks(start.0, states[i].0)
    &&& forall|i: int| 0 <= i < replies.len() ==>
        step(states[i], states[i+1], txs[i]@, #[trigger] replies[i])
}

proof fn extend<X>(start: State, txs: Batches, t: Trace<X>, b: State, r: Reply<X>)
    requires trace(start, txs, t), t.1.len() < txs.len(), valid(b),
        step(t.0.last(), b, txs[t.1.len() as int]@, r),
    ensures trace(start, txs, (t.0.push(b), t.1.push(r))),
{
    hide(tracks);
    public_targets::compose(start.0, t.0.last().0, b.0);
    let states = t.0.push(b);
    let replies = t.1.push(r);
    assert forall|i: int| 0 <= i < replies.len() implies
        step(states[i], states[i+1], txs[i]@, #[trigger] replies[i]) by {
        if i < t.1.len() { assert(step(t.0[i], t.0[i+1], txs[i]@, t.1[i])); }
    }
}

// A rejected transaction contributes no records, including those produced
// by successful edits in its discarded staging tree.
spec fn log<X>(rs: Seq<Reply<X>>, i: int, j: int) -> Log
    decreases j - i,
{
    if j <= i { seq![] } else {
        log(rs, i, j-1) + match rs[j-1] { Ok(cs) => cs.records(), Err(_) => seq![] }
    }
}

spec fn carries(a: State, b: State, cs: Log) -> bool {
    &&& tracks(a.0, b.0) && allocated(a.0, b.0)
    &&& mixed::maps(a.0, b.0, cs)
    &&& end(cs, a.1.anchor) == b.1.anchor
    &&& end(cs, a.1.focus) == b.1.focus
}

proof fn interval<X>(start: State, txs: Batches, t: Trace<X>, i: int, j: int)
    requires trace(start, txs, t), 0 <= i <= j < t.0.len(),
    ensures carries(t.0[i], t.0[j], log(t.1, i, j)),
    decreases j-i,
{
    if i < j {
        interval(start, txs, t, i, j-1);
        let a = t.0[i];
        let b = t.0[j-1];
        let c = t.0[j];
        let x = log(t.1, i, j-1);
        let r = t.1[j-1];
        assert(step(b, c, txs[j-1]@, r));
        if let Ok(cs) = r {
            public_targets::compose(a.0, b.0, c.0);
            mixed::compose_allocated(a.0, b.0, c.0);
            mixed::compose(a.0, b.0, c.0, x, cs.records());
            right(x, cs.records(), a.1.anchor, cs.records().len() as int);
            right(x, cs.records(), a.1.focus, cs.records().len() as int);
        } else {
            assert(log(t.1, i, j) =~= x);
        }
    } else {
        assert(log(t.1, i, j).len() == 0);
    }
}

// The real responses and intermediate states are retained only in ghost
// data. A failed batch consumes no IDs and the next request still runs.
fn run<H: EditHandler>(doc: &mut Document, span: &mut BlockSpan, requests: Vec<Vec<Edit>>)
    -> (t: Ghost<Trace<H::Error>>)
    requires
        valid((*old(doc), *old(span))),
        forall|i: int| 0 <= i < requests.len() ==> supported(*old(doc), #[trigger] requests@[i]@),
    ensures
        trace((*old(doc), *old(span)), requests@, t@), t@.1.len() == requests.len(),
        t@.0.last() == (*final(doc), *final(span)),
        valid((*final(doc), *final(span))),
        forall|i: int, j: int| 0 <= i <= j < t@.0.len() ==>
            #[trigger] carries(t@.0[i], t@.0[j], log(t@.1, i, j)),
{
    hide(step);
    hide(carries);
    hide(supported);
    let ghost start = (*doc, *span);
    let ghost mut states = seq![start];
    let ghost mut replies: Seq<Reply<H::Error>> = seq![];
    let mut iter = requests.into_iter();
    loop
        invariant
            iter.obeys_prophetic_iter_laws(), iter.remaining() == requests@.skip(replies.len() as int),
            iter.remaining().len() + replies.len() == requests@.len(),
            forall|i: int| 0 <= i < requests.len() ==> supported(*old(doc), #[trigger] requests@[i]@),
            start == (*old(doc), *old(span)), trace(start, requests@, (states, replies)),
            states.last() == (*doc, *span), valid((*doc, *span)),
        decreases requests@.len() - replies.len(),
    {
        let ghost count = iter.remaining().len();
        let Some(edits) = iter.next() else {
            assert(count == 0);
            proof {
                assert forall|i: int, j: int| 0 <= i <= j < states.len() implies
                    #[trigger] carries(states[i], states[j], log(replies, i, j)) by {
                    interval(start, requests@, (states, replies), i, j);
                }
            }
            return Ghost((states, replies));
        };
        let ghost i = replies.len() as int;
        assert(edits == requests@[i]);
        proof {
            public_targets::transfer(start.0, *doc, edits@);
        }
        let result = apply::<H>(doc, span, edits);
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
// This class can be checked on the requests alone, before the first
// transaction creates the paragraph and the initially selectable leaf.
spec fn for_paragraph(es: Seq<Edit>) -> bool {
    mixed::wraps(es) || forall|i: int| 0 <= i < es.len() ==> match #[trigger] es[i] {
        Edit::InsertText { at, .. } => at.block == NodeId(0),
        _ => false,
    }
}

proof fn classify(doc: Document, es: Seq<Edit>)
    requires plain::plain(doc, NodeId(0)), !plain::inline_code(doc, NodeId(0)), for_paragraph(es),
    ensures supported(doc, es),
{
    if mixed::wraps(es) {
        assert forall|i: int| 0 <= i < es.len() implies !(#[trigger] es[i] is ReplaceNodeText) by {
            assert(crate::wrapping::only_wrap(es[i]));
        }
        assert(code_batch(doc, es));
    } else {
        assert(plain::batch(doc, es));
    }
}

// The selection may be backwards, collapsed or at either edge of an empty
// paragraph. Only the two scalar offsets and the requests constrain inputs.
fn from_paragraph<H: EditHandler>(text: String, selection: BlockSpan, requests: Vec<Vec<Edit>>)
    -> (out: (Document, BlockSpan, ChangeSet, Ghost<Trace<H::Error>>))
    requires
        selection.anchor.block == NodeId(0), selection.focus.block == NodeId(0),
        selection.anchor.offset <= text@.len(), selection.focus.offset <= text@.len(),
        forall|i: int| 0 <= i < requests.len() ==> for_paragraph(#[trigger] requests@[i]@),
    ensures ({
        let (doc, span, creation, history) = out;
        let t = history@;
        &&& crate::construction::paragraph(t.0[0].0, text@, creation.records())
        &&& trace((t.0[0].0, selection), requests@, t)
        &&& t.1.len() == requests.len() && t.0.last() == (doc, span)
        &&& valid((doc, span))
        &&& forall|i: int, j: int| 0 <= i <= j < t.0.len() ==>
            #[trigger] carries(t.0[i], t.0[j], log(t.1, i, j))
    }),
{
    hide(step);
    hide(carries);
    hide(supported);
    let (mut doc, created) = crate::construction::initial::<H>(text, false).unwrap();
    let mut span = selection;
    proof {
        crate::construction::selectable(doc, text@, created.records(), selection.anchor);
        crate::construction::selectable(doc, text@, created.records(), selection.focus);
        span_bounds(doc, selection);
        assert forall|i: int| 0 <= i < requests.len() implies supported(doc, #[trigger] requests@[i]@) by {
            classify(doc, requests@[i]@);
        }
    }
    let history = run::<H>(&mut doc, &mut span, requests);
    (doc, span, created, history)
}
}
