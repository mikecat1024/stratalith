// Compose calls to the production transaction entry point. A rejected
// transaction contributes no records, even if earlier edits in it succeeded.
use crate::{BlockSpan, Document, Edit, NodeId, TextBlockPosition,
    remap::{Change, admissible, prefix, mappable}, trace::{replacement_block, single_replace},
    validation::span_bounds, wrap::{EditHandler, sound},
    mixed::targets, wrapping::{budget, in_bounds, only_wrap, eligible}};
use vstd::prelude::*;

verus! {
type State = (Document, BlockSpan);
pub(crate) type Log = Seq<Change>;
type Outcome<X> = Result<Vec<Change>, X>;

pub(crate) open spec fn ready(s: State) -> bool {
    sound(s.0) && in_bounds(s.0, s.1.anchor) && in_bounds(s.0, s.1.focus)
}

#[verifier::prophetic]
spec fn supported<H: EditHandler>(doc: Document, edits: Seq<Edit>) -> bool {
    if single_replace(edits) {
        crate::mixed::code_batch(doc, edits) || crate::mixed::available(doc, edits[0])
    } else {
        &&& crate::initial::sufficient(doc, edits) || crate::mixed::code_batch(doc, edits)
            || crate::plain::batch(doc, edits) || crate::mixed::supported::<H>(doc, edits)
        &&& doc.arena.next_id + budget(edits, edits.len() as int) <= u64::MAX
    }
}

spec fn records<X>(result: Outcome<X>) -> Log {
    match result { Ok(cs) => cs@, Err(_) => seq![] }
}

pub(crate) open spec fn end(cs: Log, p: TextBlockPosition) -> TextBlockPosition {
    prefix(cs, p, cs.len() as int)
}

spec fn carries(a: State, b: State, cs: Log) -> bool {
    &&& ready(b)
    &&& b.1.anchor == end(cs, a.1.anchor)
    &&& b.1.focus == end(cs, a.1.focus)
    &&& crate::mixed::maps(a.0, b.0, cs)
}

pub(crate) open spec fn eligible_wraps(doc: Document, es: Seq<Edit>) -> bool {
    forall|i: int| 0 <= i < es.len() && only_wrap(#[trigger] es[i]) ==> eligible(doc, es[i])
}

proof fn retain_wraps(a: Document, b: Document, es: Seq<Edit>)
    requires targets(a, b), eligible_wraps(a, es),
    ensures eligible_wraps(b, es),
{
    assert forall|i: int| 0 <= i < es.len() && only_wrap(#[trigger] es[i]) implies
        eligible(b, es[i]) by {
        assert(eligible(a, es[i]));
    }
}

proof fn unchanged(doc: Document, amount: nat)
    ensures crate::initial::effect(doc, doc, amount),
{}

// Package the two mutable outputs so a sequence can refer to each call's
// actual postcondition, including the original error or returned log.
#[verifier::rlimit(30)]
fn invoke<H: EditHandler>(s: State, edits: Vec<Edit>) -> (out: (State, Outcome<H::Error>))
    requires ready(s), supported::<H>(s.0, edits@),
    ensures
        crate::plain::batch(s.0, edits@) ==> {
            &&& out.0.0.arena.next_id == s.0.arena.next_id
            &&& out.1.is_ok() == crate::plain::valid(s.0, edits@)
            &&& out.1.is_ok() ==> crate::plain::result(s.0, out.0.0, edits@)
                && out.1.unwrap()@ == crate::plain::log(edits@, edits.len() as int)
        },
        crate::mixed::wraps(edits@) ==> records(out.1).len() == 0,
        carries(s, out.0, records(out.1)), out.1.is_err() ==> out.0 == s,
        eligible_wraps(s.0, edits@) && (crate::initial::sufficient(s.0, edits@)
            || crate::mixed::code_fits(s.0, edits@) || crate::mixed::offsets_ok::<H>(s.0, edits@)) ==> out.1.is_ok(),
        crate::mixed::code_fits(s.0, edits@) && crate::mixed::batch_targets(s.0, edits@) ==> out.1.is_ok(),
        crate::mixed::code_batch(s.0, edits@) && out.1.is_ok()
            ==> crate::mixed::code_result(s.0, out.0.0, edits@) && crate::mixed::code_fits(s.0, edits@)
                && crate::mixed::exact_result(s.0, out.0.0, edits@, out.1.unwrap()@),
        crate::mixed::code_batch(s.0, edits@) ==> targets(s.0, out.0.0)
            && out.0.0.arena.next_id == s.0.arena.next_id + used(edits@, out.1),
        crate::initial::sufficient(s.0, edits@) ==> {
            &&& crate::initial::effect(s.0, out.0.0, crate::initial::remaining(edits@, 0))
            &&& out.0.0.arena.next_id == s.0.arena.next_id + used(edits@, out.1)
        },
{
    hide(crate::mixed::batch_targets);
    // Use the verified transaction contract without unfolding tree internals.
    hide(crate::mixed::exact_result);
    hide(crate::mixed::code_batch);
    hide(crate::mixed::code_fits);
    hide(crate::mixed::code_result);
    hide(crate::mixed::offsets_ok);
    hide(crate::mixed::supported);
    hide(crate::plain::retained);
    hide(crate::plain::batch);
    hide(crate::plain::valid);
    hide(crate::plain::result);
    hide(sound);
    hide(eligible);
    hide(only_wrap);
    hide(crate::initial::effect);
    hide(crate::initial::sufficient);
    hide(crate::initial::remaining);
    hide(replacement_block);
    hide(budget);
    hide(crate::wrapping::unchanged);
    hide(crate::trace::replaced);
    hide(crate::tree::same_nodes);
    hide(crate::mixed::targets);
    hide(crate::trace::replacement_fits);
    let (mut doc, mut span) = s;
    proof {
        span_bounds(doc, span);
        if crate::plain::batch(doc, edits@) {
            plain_conditions(doc, edits@, edits@.len() as int);
        }
        if single_replace(edits@) && crate::mixed::code_batch(doc, edits@) {
            crate::mixed::single_target(doc, edits@);
        }
    }
    let result = doc.apply_edits::<H>(edits, Some(&mut span));
    proof {
        span_bounds(doc, span);
        if crate::plain::batch(s.0, edits@) && result.is_ok() {
            assert(crate::plain::result(s.0, doc, edits@));
            reveal(crate::plain::result);
            assert(crate::plain::valid(s.0, edits@));
        }
        if result.is_err() {
            unchanged(s.0, crate::initial::remaining(edits@, 0));
            assert(targets(s.0, s.0)) by { reveal(targets); }
        }
        if result.is_ok() && single_replace(edits@) && crate::mixed::code_batch(s.0, edits@) {
            crate::mixed::single_widths(s.0, doc, edits@, result);
        }
        assert(crate::mixed::wraps(edits@) ==> !single_replace(edits@)) by {
            reveal(only_wrap);
        }
        let cs = records(result);
        assert forall|p: TextBlockPosition| #[trigger] in_bounds(s.0, p) implies {
            &&& admissible(cs, p) && mappable(cs, p)
            &&& in_bounds(doc, end(cs, p))
            &&& end(cs, p).block == p.block && end(cs, p).affinity == p.affinity
        } by {
            if result.is_ok() && single_replace(edits@) {
                assert(crate::trace::mapped_replacement(s.0, doc, edits@[0], cs, p));
            } else if result.is_err() {
                assert(cs.len() == 0);
            }
        }
    }
    ((doc, span), result)
}

pub(crate) proof fn left(a: Log, b: Log, p: TextBlockPosition, i: int)
    requires 0 <= i <= a.len(),
    ensures prefix(a + b, p, i) == prefix(a, p, i),
    decreases i,
{
    if i > 0 {
        left(a, b, p, i-1);
        assert((a+b)[i-1] == a[i-1]);
    }
}

pub(crate) proof fn right(a: Log, b: Log, p: TextBlockPosition, i: int)
    requires 0 <= i <= b.len(),
    ensures prefix(a + b, p, a.len() + i) == prefix(b, end(a, p), i),
    decreases i,
{
    if i > 0 {
        right(a, b, p, i-1);
        assert((a+b)[a.len()+i-1] == b[i-1]);
    } else {
        left(a, b, p, a.len() as int);
    }
}

proof fn compose(a: State, b: State, c: State, x: Log, y: Log)
    requires ready(a), carries(a, b, x), carries(b, c, y),
    ensures carries(a, c, x+y),
{
    right(x, y, a.1.anchor, y.len() as int);
    right(x, y, a.1.focus, y.len() as int);
    crate::mixed::compose(a.0, b.0, c.0, x, y);
}

spec fn combined<X>(results: Seq<Outcome<X>>, n: int) -> Log
    decreases n,
{
    if n <= 0 { seq![] } else { combined(results, n-1) + records(results[n-1]) }
}

proof fn transactions<H: EditHandler>(
    states: Seq<State>, edits: Seq<Vec<Edit>>, results: Seq<Outcome<H::Error>>, n: int,
)
    requires
        states.len() == edits.len()+1, results.len() == edits.len(),
        0 <= n <= edits.len(), ready(states[0]),
        forall|i: int| 0 <= i < edits.len() ==> supported::<H>(states[i].0, #[trigger] edits[i]@),
        forall|i: int| 0 <= i < edits.len() ==>
            invoke::<H>.ensures((states[i], edits[i]), (states[i+1], #[trigger] results[i])),
    ensures
        carries(states[0], states[n], combined(results, n)),
        forall|i: int| 0 <= i < n && (#[trigger] results[i]).is_err() ==> states[i+1] == states[i],
    decreases n,
{
    if n > 0 {
        let i = n-1;
        transactions::<H>(states, edits, results, i);
        assert(invoke::<H>.requires((states[i], edits[i])));
        assert(invoke::<H>.ensures((states[i], edits[i]), (states[i+1], results[i])));
        compose(states[0], states[i], states[n], combined(results, i), records(results[i]));
    }
}
}

use crate::initial::{effect, remaining, room, sufficient, transfer, included};

verus! {
type Batches = Seq<Vec<Edit>>;

spec fn used<X>(es: Seq<Edit>, result: Outcome<X>) -> nat {
    if result.is_ok() { budget(es, es.len() as int) } else { 0 }
}

spec fn consumed<X>(batches: Batches, results: Seq<Outcome<X>>, n: int) -> nat
    decreases n,
{
    if n <= 0 { 0 } else {
        consumed(batches, results, n-1) + used(batches[n-1]@, results[n-1])
    }
}

// Reserve enough space even if every transaction succeeds. These quantities
// are mathematical integers and are never allocated by the editor.
spec fn ids(batches: Batches, i: int) -> nat
    decreases batches.len()-i,
{
    if 0 <= i < batches.len() {
        budget(batches[i]@, batches[i].len() as int) + ids(batches, i+1)
    } else { 0 }
}

spec fn scalars(batches: Batches, i: int) -> nat
    decreases batches.len()-i,
{
    if 0 <= i < batches.len() {
        remaining(batches[i]@, 0) + scalars(batches, i+1)
    } else { 0 }
}

spec fn fits(doc: Document, es: Seq<Edit>, extra: nat) -> bool {
    forall|k: int| 0 <= k < es.len() ==> room(doc, #[trigger] es[k], extra)
}

spec fn prepared(doc: Document, batches: Batches, i: int) -> bool {
    &&& doc.arena.next_id + ids(batches, i) <= u64::MAX
    &&& forall|j: int| i <= j < batches.len() ==>
        fits(doc, #[trigger] batches[j]@, scalars(batches, i))
}

proof fn contains_budget(batches: Batches, i: int, j: int)
    requires 0 <= i <= j < batches.len(),
    ensures remaining(batches[j]@, 0) <= scalars(batches, i),
    decreases j-i,
{
    if i < j { contains_budget(batches, i+1, j); }
}

proof fn next_call<H: EditHandler>(doc: Document, batches: Batches, i: int)
    requires prepared(doc, batches, i), 0 <= i < batches.len(),
    ensures sufficient(doc, batches[i]@), supported::<H>(doc, batches[i]@),
{
    let es = batches[i]@;
    assert(fits(doc, es, scalars(batches, i)));
    assert forall|k: int| 0 <= k < es.len() implies
        room(doc, #[trigger] es[k], remaining(es, 0)) by {
        assert(room(doc, es[k], scalars(batches, i)));
        if !crate::wrapping::only_wrap(es[k]) {
            let block = choose|block: NodeId| #[trigger] replacement_block(doc, es[k], block)
                && crate::cursor::subtree_width(doc.arena.nodes@, block) + scalars(batches, i) <= usize::MAX;
            assert(replacement_block(doc, es[k], block));
        }
    }
    assert(sufficient(doc, es));
    if single_replace(es) {
        assert(room(doc, es[0], remaining(es, 0)));
    }
}

proof fn carry_budget(a: Document, b: Document, batches: Batches, i: int)
    requires
        0 <= i < batches.len(), prepared(a, batches, i), sound(b),
        effect(a, b, remaining(batches[i]@, 0)),
        b.arena.next_id <= a.arena.next_id + budget(batches[i]@, batches[i].len() as int),
    ensures prepared(b, batches, i+1),
{
    assert forall|j: int| i+1 <= j < batches.len() implies
        fits(b, #[trigger] batches[j]@, scalars(batches, i+1)) by {
        let es = batches[j]@;
        assert(fits(a, es, scalars(batches, i)));
        contains_budget(batches, i+1, j);
        assert forall|k: int| 0 <= k < es.len() implies
            room(b, #[trigger] es[k], scalars(batches, i+1)) by {
            included(es, 0, k);
            transfer(a, b, es[k], remaining(batches[i]@, 0), scalars(batches, i+1));
        }
    }
}

// Only the initial state needs to satisfy the bounds. The invocation
// contracts supply each subsequent state, including a rejected call.
#[verifier::spinoff_prover]
proof fn from_initial<H: EditHandler>(
    states: Seq<State>, edits: Batches, results: Seq<Outcome<H::Error>>, n: int,
)
    requires
        states.len() == edits.len()+1, results.len() == edits.len(),
        0 <= n <= edits.len(), ready(states[0]), prepared(states[0].0, edits, 0),
        forall|i: int| 0 <= i < edits.len() ==>
            invoke::<H>.ensures((states[i], edits[i]), (states[i+1], #[trigger] results[i])),
    ensures
        prepared(states[n].0, edits, n), targets(states[0].0, states[n].0),
        forall|j: int| 0 <= j < n && eligible_wraps(states[0].0, edits[j]@)
            ==> (#[trigger] results[j]).is_ok(),
        states[n].0.arena.next_id == states[0].0.arena.next_id + consumed(edits, results, n),
        carries(states[0], states[n], combined(results, n)),
        forall|i: int| 0 <= i < n && (#[trigger] results[i]).is_err() ==> states[i+1] == states[i],
    decreases n,
{
    hide(sound);
    hide(in_bounds);
    hide(crate::initial::growth);
    hide(budget);
    hide(crate::mixed::wraps);
    hide(crate::initial::stable);
    hide(prepared);
    hide(crate::mixed::exact_result);
    hide(crate::plain::batch);
    hide(crate::plain::result);
    hide(crate::plain::valid);
    hide(crate::mixed::code_batch);
    hide(crate::mixed::code_result);
    hide(crate::mixed::code_fits);
    hide(crate::mixed::offsets_ok);
    hide(eligible_wraps);
    hide(supported);
    hide(sufficient);
    if n > 0 {
        let i = n-1;
        from_initial::<H>(states, edits, results, i);
        next_call::<H>(states[i].0, edits, i);
        assert(invoke::<H>.requires((states[i], edits[i])));
        assert(invoke::<H>.ensures((states[i], edits[i]), (states[i+1], results[i])));
        assert(targets(states[i].0, states[n].0));
        if eligible_wraps(states[0].0, edits[i]@) {
            retain_wraps(states[0].0, states[i].0, edits[i]@);
            assert(results[i].is_ok());
        }
        carry_budget(states[i].0, states[n].0, edits, i);
        compose(states[0], states[i], states[n], combined(results, i), records(results[i]));
    }
}
}

verus! {
proof fn all_consumed<X>(edits: Batches, results: Seq<Outcome<X>>, n: int)
    requires 0 <= n <= edits.len(), results.len() == edits.len(),
        forall|i: int| 0 <= i < n ==> (#[trigger] results[i]).is_ok(),
    ensures consumed(edits, results, n) + ids(edits, n) == ids(edits, 0),
    decreases n,
{
    if n > 0 {
        all_consumed(edits, results, n-1);
        assert(results[n-1].is_ok());
    }
}

// No eligibility check on an intermediate document is needed when every
// requested block and existing list is already eligible in the first tree.
proof fn all_succeed<H: EditHandler>(
    states: Seq<State>, edits: Batches, results: Seq<Outcome<H::Error>>,
)
    requires
        states.len() == edits.len()+1, results.len() == edits.len(),
        ready(states[0]), prepared(states[0].0, edits, 0),
        forall|i: int| 0 <= i < edits.len() ==> eligible_wraps(states[0].0, #[trigger] edits[i]@),
        forall|i: int| 0 <= i < edits.len() ==>
            invoke::<H>.ensures((states[i], edits[i]), (states[i+1], #[trigger] results[i])),
    ensures
        forall|i: int| 0 <= i < edits.len() ==> (#[trigger] results[i]).is_ok(),
        states.last().0.arena.next_id == states[0].0.arena.next_id + ids(edits, 0),
        carries(states[0], states.last(), combined(results, edits.len() as int)),
{
    hide(eligible_wraps);
    let n = edits.len() as int;
    from_initial::<H>(states, edits, results, n);
    assert forall|i: int| 0 <= i < n implies (#[trigger] results[i]).is_ok() by {
        assert(eligible_wraps(states[0].0, edits[i]@));
    }
    all_consumed(edits, results, n);
}
}

verus! {
// A rejected transaction contributes no scalar changes, even if some of its
// staged edits succeeded before the error.
spec fn committed_width<X>(initial: nat, id: NodeId, batches: Batches, results: Seq<Outcome<X>>, n: int) -> nat
    decreases n,
{
    if n <= 0 { initial } else {
        let prior = committed_width(initial, id, batches, results, n-1);
        let es = batches[n-1]@;
        if results[n-1].is_ok() { crate::mixed::width_from(prior, es, es.len() as int, id) }
        else { prior }
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn code_transactions<H: EditHandler>(
    states: Seq<State>, edits: Batches, results: Seq<Outcome<H::Error>>, n: int, id: NodeId,
)
    requires
        states.len() == edits.len()+1, results.len() == edits.len(),
        0 <= n <= edits.len(), ready(states[0]), crate::mixed::code_node(states[0].0, id),
        forall|i: int| 0 <= i < edits.len() ==> {
            let es = #[trigger] edits[i]@;
            &&& crate::mixed::code_batch(states[i].0, es)
            &&& states[i].0.arena.next_id + budget(es, es.len() as int) <= u64::MAX
        },
        forall|i: int| 0 <= i < edits.len() ==>
            invoke::<H>.ensures((states[i], edits[i]), (states[i+1], #[trigger] results[i])),
    ensures
        carries(states[0], states[n], combined(results, n)),
        crate::mixed::code_node(states[n].0, id),
        crate::cursor::node_width(states[n].0.arena.nodes@[id.0].kind)
            == committed_width(crate::cursor::node_width(states[0].0.arena.nodes@[id.0].kind), id, edits, results, n),
    decreases n,
{
    hide(crate::mixed::exact_result);
    hide(crate::mixed::created);
    hide(crate::mixed::preserves_kinds);
    hide(crate::mixed::same_shape);
    hide(crate::mixed::allocated);
    hide(crate::plain::batch);
    hide(crate::plain::valid);
    hide(crate::plain::result);
    transactions::<H>(states, edits, results, n);
    if n > 0 {
        let i = n-1;
        code_transactions::<H>(states, edits, results, i, id);
        assert(invoke::<H>.requires((states[i], edits[i])));
        assert(invoke::<H>.ensures((states[i], edits[i]), (states[n], results[i])));
    }
}
}

use crate::mixed::{code_node, code_batch, code_fits, code_width, width_from};
use crate::typing::insertion;
use crate::cursor::node_width;

verus! {
type Widths = IMap<NodeId, nat>;

spec fn offsets_fit(w: Widths, es: Seq<Edit>) -> bool {
    forall|i: int| 0 <= i < es.len() ==> match insertion(#[trigger] es[i]) {
        Some((at, _)) => at.offset <= width_from(w[at.block], es, i, at.block),
        None => match es[i] {
            Edit::Delete(span) => crate::mixed::range_fits(span,
                width_from(w[span.anchor.block], es, i, span.anchor.block)),
            _ => true,
        },
    }
}

// The prediction reads only the original tree and the requested commands.
// A single bad offset discards every tentative width in the batch.
spec fn predicted(doc: Document, batches: Batches, n: int) -> Widths
    decreases n, 0int,
{
    if n <= 0 {
        IMap::new(|id: NodeId| code_node(doc, id), |id: NodeId| node_width(doc.arena.nodes@[id.0].kind))
    } else {
        let prior = predicted(doc, batches, n-1);
        let es = batches[n-1]@;
        if succeeds(doc, batches, n-1) {
            IMap::new(|id: NodeId| prior.contains_key(id),
                |id: NodeId| width_from(prior[id], es, es.len() as int, id))
        } else { prior }
    }
}

spec fn planned(w: Widths, es: Seq<Edit>) -> bool {
    forall|i: int| 0 <= i < es.len() ==> match insertion(#[trigger] es[i]) {
        Some((at, _)) => w.contains_key(at.block),
        None => match es[i] {
            Edit::ReplaceNodeText { node, text } => w.contains_key(node)
                && width_from(w[node], es, i, node) <= usize::MAX && text@.len() <= usize::MAX,
            Edit::Delete(span) => span.anchor.block == span.focus.block && w.contains_key(span.anchor.block),
            _ => only_wrap(es[i]),
        },
    }
}

spec fn matches_widths(doc: Document, w: Widths) -> bool {
    forall|id: NodeId| #[trigger] w.contains_key(id) ==> code_node(doc, id)
        && node_width(doc.arena.nodes@[id.0].kind) == w[id]
}

// Each batch must fit while staged, but only successful batches advance
// the allocator. The prediction uses no runtime outcomes.
spec fn predicted_ids(doc: Document, batches: Batches, n: int) -> nat
    decreases n, 0int,
{
    if n <= 0 { 0 } else {
        let es = batches[n-1]@;
        let prior = predicted_ids(doc, batches, n-1);
        if succeeds(doc, batches, n-1) {
            prior + budget(es, es.len() as int)
        } else { prior }
    }
}

proof fn predict_call(doc: Document, w: Widths, es: Seq<Edit>)
    requires matches_widths(doc, w), planned(w, es),
    ensures code_batch(doc, es),
        code_fits(doc, es) == offsets_fit(w, es),
{
    assert forall|i: int| 0 <= i < es.len() implies {
        let edit = #[trigger] es[i];
        &&& match insertion(edit) {
            Some((at, _)) => code_node(doc, at.block)
                && code_width(doc, es, i, at.block) == width_from(w[at.block], es, i, at.block),
            None => match edit {
                Edit::ReplaceNodeText { node, text } => code_node(doc, node)
                    && code_width(doc, es, i, node) <= usize::MAX && text@.len() <= usize::MAX,
                Edit::Delete(span) => crate::mixed::code_range(doc, span)
                    && code_width(doc, es, i, span.anchor.block)
                        == width_from(w[span.anchor.block], es, i, span.anchor.block),
                _ => only_wrap(edit),
            },
        }
    } by {
        if let Some((at, _)) = insertion(es[i]) { assert(w.contains_key(at.block)); }
        if let Edit::ReplaceNodeText { node, .. } = es[i] { assert(w.contains_key(node)); }
        if let Edit::Delete(span) = es[i] { assert(w.contains_key(span.anchor.block)); }
    }
}

spec fn predicted_parents(doc: Document, edits: Batches, n: int) -> crate::mixed::Parents
    decreases n,
{
    if n <= 0 { crate::mixed::parents(doc) } else {
        let prior = predicted_parents(doc, edits, n-1);
        let es = edits[n-1]@;
        if succeeds(doc, edits, n-1) {
            crate::mixed::parent_batch(prior, doc.arena.next_id + predicted_ids(doc, edits, n-1),
                es, es.len() as int)
        } else { prior }
    }
}

spec fn predicted_order(doc: Document, edits: Batches, n: int) -> crate::order::Order
    decreases n,
{
    if n <= 0 { crate::order::order(doc) } else {
        let prior = predicted_order(doc, edits, n-1);
        let es = edits[n-1]@;
        if succeeds(doc, edits, n-1) {
            crate::order::batch(prior, predicted_parents(doc, edits, n-1),
                doc.arena.next_id + predicted_ids(doc, edits, n-1), es, es.len() as int)
        } else { prior }
    }
}

spec fn live_list(doc: Document, id: NodeId) -> bool {
    doc.arena.nodes@.contains_key(id.0) && doc.arena.nodes@[id.0].kind is List
}

// A list can be named by later batches only after its creation commits.
// The allocation offset counts all wraps preceding it in its own batch.
pub(crate) open spec fn creates_list(es: Seq<Edit>, base: int, j: int, id: NodeId) -> bool {
    &&& 0 <= j < es.len()
    &&& match es[j] { Edit::WrapInList { list: crate::ListTarget::New(_), .. } => true, _ => false }
    &&& id.0 == base + budget(es, j)
}

spec fn known_list(doc: Document, edits: Batches, n: int, id: NodeId) -> bool
    decreases n, 0int,
{
    if n <= 0 { live_list(doc, id) } else {
        let es = edits[n-1]@;
        known_list(doc, edits, n-1, id) || (succeeds(doc, edits, n-1)
            && crate::mixed::earlier_list(es, doc.arena.next_id + predicted_ids(doc, edits, n-1),
                es.len() as int, id))
    }
}

spec fn wrap_blocks(doc: Document, es: Seq<Edit>) -> bool {
    forall|j: int| 0 <= j < es.len() ==> match #[trigger] es[j] {
        Edit::WrapInList { block, .. } | Edit::WrapInQuote(block) =>
            eligible(doc, Edit::WrapInQuote(block)),
        _ => true,
    }
}

spec fn known_targets(doc: Document, edits: Batches, i: int) -> bool
    decreases i, 1int,
{
    let es = edits[i]@;
    i >= 0 && wrap_blocks(doc, es) && forall|j: int| 0 <= j < es.len() ==> match #[trigger] es[j] {
        Edit::WrapInList { list: crate::ListTarget::Existing(id), .. } =>
            known_list(doc, edits, i, id)
                || crate::mixed::earlier_list(es, doc.arena.next_id + predicted_ids(doc, edits, i), j, id),
        _ => true,
    }
}

spec fn succeeds(doc: Document, edits: Batches, i: int) -> bool
    decreases i, 2int,
{
    i >= 0 && known_targets(doc, edits, i) && offsets_fit(predicted(doc, edits, i), edits[i]@)
}

spec fn wrappable(doc: Document, id: NodeId) -> bool {
    eligible(doc, Edit::WrapInQuote(id))
}

spec fn targets_present(doc: Document, edits: Batches, i: int, current: Document) -> bool {
    &&& forall|id: NodeId| #[trigger] known_list(doc, edits, i, id) == live_list(current, id)
    &&& forall|id: NodeId| #[trigger] wrappable(current, id) == wrappable(doc, id)
}

proof fn resolve_targets(doc: Document, edits: Batches, i: int, current: Document)
    requires 0 <= i < edits.len(),
        targets(doc, current), targets_present(doc, edits, i, current),
        current.arena.next_id == doc.arena.next_id + predicted_ids(doc, edits, i),
    ensures crate::mixed::batch_targets(current, edits[i]@) == known_targets(doc, edits, i),
{
    hide(crate::mixed::earlier_list);
    let es = edits[i]@;
    if !known_targets(doc, edits, i) {
        if crate::mixed::batch_targets(current, es) {
            assert forall|j: int| 0 <= j < es.len() implies match #[trigger] es[j] {
                Edit::WrapInList { block, .. } | Edit::WrapInQuote(block) =>
                    eligible(doc, Edit::WrapInQuote(block)),
                _ => true,
            } by {
                match es[j] {
                    Edit::WrapInList { block, .. } | Edit::WrapInQuote(block) => {
                        assert(wrappable(current, block));
                        assert(wrappable(doc, block));
                    },
                    _ => {},
                }
            }
            assert(wrap_blocks(doc, es));
            assert forall|j: int| 0 <= j < es.len() implies match #[trigger] es[j] {
                Edit::WrapInList { list: crate::ListTarget::Existing(id), .. } =>
                    known_list(doc, edits, i, id)
                        || crate::mixed::earlier_list(es, current.arena.next_id as int, j, id),
                _ => true,
            } by {
                if let Edit::WrapInList { list: crate::ListTarget::Existing(id), .. } = es[j] {
                    assert(known_list(doc, edits, i, id) == live_list(current, id));
                }
            }
        }
        return;
    }
    assert forall|j: int| 0 <= j < es.len() && only_wrap(#[trigger] es[j]) implies
        eligible(current, es[j]) || match es[j] {
            Edit::WrapInList { block, list: crate::ListTarget::Existing(id) } =>
                eligible(current, Edit::WrapInQuote(block))
                    && crate::mixed::earlier_list(es, current.arena.next_id as int, j, id),
            _ => false,
        } by {
        if let Edit::WrapInList { block, list: crate::ListTarget::Existing(id) } = es[j] {
            assert(eligible(current, Edit::WrapInQuote(block)));
            if known_list(doc, edits, i, id) { assert(live_list(current, id)); }
        }
    }
}

// A known allocation is a list item when it is the final ID of either
// kind of list wrap. No other operation can also own that ID.
spec fn item_id(es: Seq<Edit>, base: int, k: int, id: NodeId) -> bool {
    &&& 0 <= k < es.len()
    &&& es[k] is WrapInList
    &&& id.0 + 1 == base + budget(es, k+1)
}

proof fn invalid_list_reference<H: EditHandler>(
    s: State, edits: Vec<Edit>, after: State, result: Outcome<H::Error>,
    i: int, block: NodeId, id: NodeId,
)
    requires ready(s), crate::mixed::code_batch(s.0, edits@),
        s.0.arena.next_id + budget(edits@, edits.len() as int) <= u64::MAX,
        0 <= i < edits.len(),
        edits@[i] == (Edit::WrapInList { block, list: crate::ListTarget::Existing(id) }),
        id.0 >= s.0.arena.next_id + budget(edits@, i)
            || (exists|k: int| k < i && #[trigger] item_id(edits@, s.0.arena.next_id as int, k, id)),
        invoke::<H>.ensures((s, edits), (after, result)),
    ensures invoke::<H>.requires((s, edits)), result.is_err(), after == s, records(result).len() == 0,
{
    let es = edits@;
    let base = s.0.arena.next_id as int;
    if result.is_ok() {
        assert(crate::mixed::batch_targets(s.0, es));
        let forward = id.0 >= base + budget(es, i);
        if !forward {
            let k = choose|k: int| k < i && #[trigger] item_id(es, base, k, id);
            assert(budget(es, k+1) == budget(es, k) + crate::wrapping::cost(es[k]));
            assert(id.0 >= base);
        }
        assert(!s.0.arena.nodes@.contains_key(id.0));
        assert(crate::mixed::earlier_list(es, base, i, id));
        let j = choose|j: int| j < i && #[trigger] creates_list(es, base, j, id);
        assert(budget(es, j+1) == budget(es, j) + 2);
        crate::wrapping::monotone(es, j+1, i);
        let k = choose|k: int| k < i && #[trigger] item_id(es, base, k, id);
        if k < j {
            crate::wrapping::monotone(es, k+1, j);
        } else {
            crate::wrapping::monotone(es, j+1, k+1);
        }
    }
}

#[verifier::spinoff_prover]
proof fn target_source(a: Document, b: Document, es: Seq<Edit>, id: NodeId)
    requires crate::mixed::code_result(a, b, es), b.arena.nodes@.contains_key(id.0),
        b.arena.next_id == a.arena.next_id + budget(es, es.len() as int),
    ensures wrappable(b, id) ==> wrappable(a, id),
        live_list(b, id) ==> live_list(a, id) || crate::mixed::earlier_list(es,
            a.arena.next_id as int, es.len() as int, id),
{
    hide(crate::order::batch);
    hide(crate::mixed::parent_batch);
    hide(crate::mixed::parents);
    hide(crate::order::order);
    hide(crate::mixed::same_shape);
    hide(crate::mixed::batch_targets);
    let base = a.arena.next_id as int;
    if a.arena.nodes@.contains_key(id.0) {
        assert(crate::mixed::kept(a, b, id.0));
    } else {
        let j = crate::mixed::allocation_index(es, es.len() as int, id.0 - base);
        assert(crate::mixed::created(b, es[j], base + budget(es, j)));
        crate::wrapping::monotone(es, j+1, es.len() as int);
        assert(budget(es, j+1) == budget(es, j) + crate::wrapping::cost(es[j]));
        let first = base + budget(es, j);
        if id.0 != first {
            assert(id.0 == first + 1 && crate::wrapping::cost(es[j]) == 2);
            assert(b.arena.nodes@[id.0].kind is ListItem);
        } else if live_list(b, id) {
            assert(creates_list(es, base, j, id));
            assert(crate::mixed::earlier_list(es, base, es.len() as int, id));
        }
    }
}

proof fn advance_targets(doc: Document, edits: Batches, i: int, a: Document, b: Document)
    requires 0 <= i < edits.len(), targets_present(doc, edits, i, a), targets(a, b),
        a.arena.next_id == doc.arena.next_id + predicted_ids(doc, edits, i),
        if succeeds(doc, edits, i) {
            crate::mixed::code_result(a, b, edits[i]@)
                && b.arena.next_id == a.arena.next_id + budget(edits[i]@, edits[i].len() as int)
        } else { a == b },
    ensures targets_present(doc, edits, i+1, b),
{
    hide(budget);
    let es = edits[i]@;
    let base = doc.arena.next_id + predicted_ids(doc, edits, i);
    assert forall|id: NodeId| #[trigger] wrappable(b, id) == wrappable(doc, id) by {
        assert(wrappable(a, id) == wrappable(doc, id));
        if succeeds(doc, edits, i) && wrappable(b, id) {
            target_source(a, b, es, id);
        }
    }
    assert forall|id: NodeId| #[trigger] known_list(doc, edits, i+1, id) == live_list(b, id) by {
        assert(known_list(doc, edits, i, id) == live_list(a, id));
        assert(known_list(doc, edits, i+1, id) == (known_list(doc, edits, i, id)
            || (succeeds(doc, edits, i) && crate::mixed::earlier_list(es, base, es.len() as int, id))));
        if succeeds(doc, edits, i) {
            if live_list(b, id) {
                target_source(a, b, es, id);
                assert(known_list(doc, edits, i+1, id));
            } else if known_list(doc, edits, i+1, id) && !known_list(doc, edits, i, id) {
                assert(crate::mixed::earlier_list(es, base, es.len() as int, id));
                let j = choose|j: int| j < es.len() && #[trigger] creates_list(es, base, j, id);
                assert(crate::mixed::created(b, es[j], base + budget(es, j)));
            }
        }
    }
}

proof fn prediction_step(doc: Document, edits: Batches, i: int)
    requires 0 <= i < edits.len(),
    ensures ({
        let es = edits[i]@;
        let ok = succeeds(doc, edits, i);
        let w = predicted(doc, edits, i);
        let next = predicted(doc, edits, i+1);
        &&& ok == (known_targets(doc, edits, i) && offsets_fit(w, es))
        &&& predicted_ids(doc, edits, i+1) == predicted_ids(doc, edits, i)
            + if ok { budget(es, es.len() as int) } else { 0nat }
        &&& forall|k: NodeId| #[trigger] next.contains_key(k) == w.contains_key(k)
        &&& forall|k: NodeId| #[trigger] next.contains_key(k) ==>
            next[k] == if ok { width_from(w[k], es, es.len() as int, k) } else { w[k] }
    }),
{
    hide(width_from);
    hide(offsets_fit);
    hide(budget);
}

proof fn identity_structure(doc: Document)
    ensures crate::mixed::preserves_kinds(doc, doc), crate::mixed::same_shape(doc, doc),
        crate::mixed::allocated(doc, doc),
{}

#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn predict_sequence<H: EditHandler>(
    states: Seq<State>, edits: Batches, results: Seq<Outcome<H::Error>>, n: int,
)
    requires
        n < states.len(), n <= results.len(),
        0 <= n <= edits.len(), ready(states[0]),
        forall|i: int| 0 <= i < edits.len() ==> {
            let es = #[trigger] edits[i]@;
            let doc = states[0].0;
            &&& planned(predicted(doc, edits, i), es)
            &&& doc.arena.next_id + predicted_ids(doc, edits, i) + budget(es, es.len() as int) <= u64::MAX
        },
        forall|i: int| 0 <= i < n ==>
            invoke::<H>.ensures((states[i], edits[i]), (states[i+1], #[trigger] results[i])),
    ensures
        carries(states[0], states[n], combined(results, n)),
        crate::mixed::preserves_kinds(states[0].0, states[n].0),
        crate::mixed::allocated(states[0].0, states[n].0),
        targets_present(states[0].0, edits, n, states[n].0),
        crate::order::order(states[n].0) == predicted_order(states[0].0, edits, n),
        crate::mixed::parents(states[n].0) == predicted_parents(states[0].0, edits, n),
        predicted_ids(states[0].0, edits, n) == 0 ==> crate::mixed::same_shape(states[0].0, states[n].0),
        targets(states[0].0, states[n].0),
        states[n].0.arena.next_id == states[0].0.arena.next_id + predicted_ids(states[0].0, edits, n),
        matches_widths(states[n].0, predicted(states[0].0, edits, n)),
        forall|i: int| 0 <= i < n ==> (#[trigger] results[i]).is_ok()
            == succeeds(states[0].0, edits, i),
        forall|i: int| 0 <= i < n && (#[trigger] results[i]).is_err() ==> states[i+1] == states[i],
    decreases n,
{
    hide(crate::mixed::preserves_kinds);
    hide(crate::mixed::same_shape);
    hide(crate::mixed::allocated);
    hide(crate::mixed::maps);
    hide(crate::mixed::wraps);
    hide(crate::mixed::kept);
    hide(node_width);
    hide(code_node);
    hide(succeeds);
    hide(predicted);
    hide(predicted_ids);
    hide(known_targets);
    hide(wrap_blocks);
    hide(targets_present);
    hide(known_list);
    hide(crate::mixed::batch_targets);
    hide(crate::mixed::created);
    hide(crate::mixed::reparent);
    hide(creates_list);
    hide(live_list);
    hide(planned);
    hide(crate::order::order);
    hide(crate::order::batch);
    hide(crate::mixed::parents);
    hide(crate::mixed::parent_batch);
    hide(crate::mixed::exact_result);
    hide(crate::mixed::supported);
    hide(crate::mixed::available);
    hide(sound);
    hide(budget);
    hide(crate::plain::batch);
    hide(crate::plain::result);
    hide(crate::plain::valid);
    hide(width_from);
    hide(code_batch);
    hide(code_fits);
    hide(offsets_fit);
    hide(eligible_wraps);
    hide(crate::initial::sufficient);
    hide(crate::initial::effect);
    hide(crate::mixed::offsets_ok);
    if n == 0 {
        identity_structure(states[0].0);
        reveal(crate::mixed::maps);
        reveal(crate::mixed::kept);
        reveal(code_node);
        reveal(targets_present);
        reveal(predicted);
        reveal(predicted_ids);
        reveal(known_list);
    } else {
        let i = n-1;
        predict_sequence::<H>(states, edits, results, i);
        prediction_step(states[0].0, edits, i);
        let w = predicted(states[0].0, edits, i);
        let es = edits[i]@;
        predict_call(states[i].0, w, es);
        resolve_targets(states[0].0, edits, i, states[i].0);
        assert(invoke::<H>.requires((states[i], edits[i])));
        assert(invoke::<H>.ensures((states[i], edits[i]), (states[n], results[i])));
        assert(results[i].is_ok() == succeeds(states[0].0, edits, i));
        assert(targets(states[i].0, states[n].0));
        if results[i].is_err() { identity_structure(states[i].0); }
        advance_targets(states[0].0, edits, i, states[i].0, states[n].0);
        crate::mixed::compose_kinds(states[0].0, states[i].0, states[n].0);
        crate::mixed::compose_allocated(states[0].0, states[i].0, states[n].0);
        if predicted_ids(states[0].0, edits, n) == 0 {
            crate::mixed::compose_shape(states[0].0, states[i].0, states[n].0);
        }
        assert(states[n].0.arena.next_id == states[i].0.arena.next_id + used(es, results[i]));
        compose(states[0], states[i], states[n], combined(results, i), records(results[i]));
        let next = predicted(states[0].0, edits, n);
        assert forall|id: NodeId| #[trigger] next.contains_key(id) implies code_node(states[n].0, id)
            && node_width(states[n].0.arena.nodes@[id.0].kind) == next[id] by {
            assert(w.contains_key(id));
            assert(code_node(states[i].0, id));
        }
    }
}

// Retain just the facts about wrapper allocation from a successful batch.
proof fn wrapper_step<H: EditHandler>(
    a: State, b: State, es: Vec<Edit>, result: Outcome<H::Error>, j: int,
)
    requires code_batch(a.0, es@), invoke::<H>.ensures((a, es), (b, result)),
    ensures result.is_err() ==> b == a,
        result.is_ok() ==> crate::mixed::preserves_kinds(a.0, b.0),
        result.is_ok() && 0 <= j < es.len() ==>
            crate::mixed::created(b.0, es@[j], a.0.arena.next_id + budget(es@, j)),
{
    hide(crate::mixed::created);
    hide(crate::mixed::preserves_kinds);
    hide(crate::mixed::exact_result);
    hide(code_batch);
    hide(code_fits);
    hide(budget);
    if result.is_ok() {
        assert(crate::mixed::code_result(a.0, b.0, es@));
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn wrapper_ids<H: EditHandler>(
    states: Seq<State>, edits: Batches, results: Seq<Outcome<H::Error>>, n: int, batch: int, j: int,
)
    requires
        0 <= batch < n, 0 <= j < edits[batch]@.len(),
        succeeds(states[0].0, edits, batch),
        states.len() == edits.len()+1, results.len() == edits.len(),
        0 <= n <= edits.len(), ready(states[0]),
        forall|i: int| 0 <= i < edits.len() ==> {
            let es = #[trigger] edits[i]@;
            let doc = states[0].0;
            &&& planned(predicted(doc, edits, i), es)
            &&& doc.arena.next_id + predicted_ids(doc, edits, i) + budget(es, es.len() as int) <= u64::MAX
        },
        forall|i: int| 0 <= i < edits.len() ==>
            invoke::<H>.ensures((states[i], edits[i]), (states[i+1], #[trigger] results[i])),
    ensures crate::mixed::created(states[n].0, edits[batch]@[j],
        states[0].0.arena.next_id + predicted_ids(states[0].0, edits, batch) + budget(edits[batch]@, j)),
    decreases n,
{
    hide(crate::mixed::created);
    hide(crate::mixed::preserves_kinds);
    hide(crate::mixed::code_result);
    hide(crate::mixed::exact_result);
    hide(crate::mixed::maps);
    hide(crate::mixed::targets);
    hide(ready);
    hide(carries);
    hide(planned);
    hide(succeeds);
    hide(predicted_ids);
    hide(predicted);
    hide(code_batch);
    hide(code_fits);
    hide(budget);
    hide(targets_present);
    hide(matches_widths);
    let i = n - 1;
    let doc = states[0].0;
    let es = edits[i]@;
    predict_sequence::<H>(states, edits, results, i);
    predict_call(states[i].0, predicted(doc, edits, i), es);
    assert(invoke::<H>.ensures((states[i], edits[i]), (states[n], results[i])));
    wrapper_step::<H>(states[i], states[n], edits[i], results[i], j);
    if i == batch {
        predict_sequence::<H>(states, edits, results, n);
        assert(results[i].is_ok() == succeeds(doc, edits, i));
        assert(states[i].0.arena.next_id == doc.arena.next_id + predicted_ids(doc, edits, i));
    } else {
        wrapper_ids::<H>(states, edits, results, i, batch, j);
        if results[i].is_ok() {
            crate::mixed::retain_created(states[i].0, states[n].0, edits[batch]@[j],
                doc.arena.next_id + predicted_ids(doc, edits, batch) + budget(edits[batch]@, j));
        }
    }
}

spec fn predicted_history(doc: Document, edits: Batches, n: int) -> (crate::mixed::Texts, Log)
    decreases n,
{
    if n <= 0 {
        (IMap::new(|id: NodeId| code_node(doc, id), |id: NodeId| crate::plain::content(doc, id)), seq![])
    } else {
        let prior = predicted_history(doc, edits, n-1);
        let es = edits[n-1]@;
        if succeeds(doc, edits, n-1) {
            let next = crate::mixed::code_history(prior.0, es, es.len() as int);
            (next.0, prior.1 + next.1)
        } else { prior }
    }
}

proof fn exact_sequence<H: EditHandler>(
    states: Seq<State>, edits: Batches, results: Seq<Outcome<H::Error>>, n: int, id: NodeId,
)
    requires code_node(states[0].0, id),
        states.len() == edits.len()+1, results.len() == edits.len(),
        0 <= n <= edits.len(), ready(states[0]),
        forall|i: int| 0 <= i < edits.len() ==> {
            let es = #[trigger] edits[i]@;
            let doc = states[0].0;
            &&& planned(predicted(doc, edits, i), es)
            &&& doc.arena.next_id + predicted_ids(doc, edits, i) + budget(es, es.len() as int) <= u64::MAX
        },
        forall|i: int| 0 <= i < edits.len() ==>
            invoke::<H>.ensures((states[i], edits[i]), (states[i+1], #[trigger] results[i])),
    ensures
        predicted(states[0].0, edits, n).contains_key(id),
        crate::mixed::tracked(states[n].0, id, predicted_history(states[0].0, edits, n).0),
        combined(results, n) == predicted_history(states[0].0, edits, n).1,
        forall|k: NodeId| #[trigger] predicted(states[0].0, edits, n).contains_key(k)
            ==> code_node(states[0].0, k),
    decreases n,
{
    hide(offsets_fit);
    hide(plain::result);
    hide(plain::batch);
    hide(crate::initial::effect);
    hide(crate::mixed::supported);
    hide(crate::mixed::offsets_ok);
    hide(sound);
    hide(code_batch);
    hide(planned);
    hide(succeeds);
    hide(wrap_blocks);
    hide(predicted_ids);
    hide(crate::mixed::code_result);
    hide(crate::mixed::code_history);

    hide(crate::plain::content);
    if n > 0 {
        let i = n-1;
        let doc = states[0].0;
        exact_sequence::<H>(states, edits, results, i, id);
        prediction_step(doc, edits, i);
        predict_sequence::<H>(states, edits, results, n);
        predict_sequence::<H>(states, edits, results, i);
        let w = predicted(doc, edits, i);
        let es = edits[i]@;
        predict_call(states[i].0, w, es);
        assert(code_node(states[i].0, id));
        assert(invoke::<H>.ensures((states[i], edits[i]), (states[n], results[i])));
        if results[i].is_ok() {
            let v = predicted_history(doc, edits, i).0;
            assert forall|j: int| 0 <= j < es.len() implies match #[trigger] es[j] {
                Edit::ReplaceNodeText { node, .. } => v.contains_key(node)
                    && v[node] == crate::plain::content(states[i].0, node),
                _ => true,
            } by {
                if let Edit::ReplaceNodeText { node, .. } = es[j] {
                    reveal(planned);
                    assert(w.contains_key(node));
                    exact_sequence::<H>(states, edits, results, i, node);
                }
            }
            assert(crate::mixed::seed(states[i].0, es, v));
            assert(crate::mixed::exact_result(states[i].0, states[n].0, es, results[i].unwrap()@));
        } else {
            assert(combined(results, n) =~= combined(results, i));
        }
    }
}

spec fn text_log(cs: Log) -> bool {
    forall|i: int| 0 <= i < cs.len() ==> (#[trigger] cs[i] is Insert || cs[i] is Delete)
}

proof fn append_text(a: Log, b: Log)
    requires text_log(a), text_log(b),
    ensures text_log(a + b),
{
    assert forall|i: int| 0 <= i < (a + b).len() implies
        (#[trigger] (a + b)[i] is Insert || (a + b)[i] is Delete) by {
        if i < a.len() { assert((a + b)[i] == a[i]); }
        else { assert((a + b)[i] == b[i-a.len()]); }
    }
}

proof fn batch_records(v: crate::mixed::Texts, es: Seq<Edit>, n: int)
    requires 0 <= n <= es.len(),
    ensures text_log(crate::mixed::code_history(v, es, n).1),
    decreases n,
{
    if n > 0 {
        batch_records(v, es, n-1);
        let (prior, log) = crate::mixed::code_history(v, es, n-1);
        let delta = match es[n-1] {
            Edit::ReplaceNodeText { node, text } => crate::replacement::log(node, prior[node], text@),
            _ => crate::mixed::code_delta(es[n-1]),
        };
        assert forall|i: int| 0 <= i < delta.len() implies
            (#[trigger] delta[i] is Insert || delta[i] is Delete) by {
            assert(i == 0 || i == 1);
        }
        append_text(log, delta);
    }
}

proof fn history_records(doc: Document, edits: Batches, n: int)
    requires 0 <= n <= edits.len(),
    ensures text_log(predicted_history(doc, edits, n).1),
    decreases n,
{
    hide(succeeds);
    if n > 0 {
        history_records(doc, edits, n-1);
        let prior = predicted_history(doc, edits, n-1);
        let es = edits[n-1]@;
        batch_records(prior.0, es, es.len() as int);
        append_text(prior.1, crate::mixed::code_history(prior.0, es, es.len() as int).1);
    }
}

// Use mathematical offsets throughout, including between the delete and
// insert records of a replacement. A deletion removes only the part to
// the left of this cursor.
spec fn scalar_offset(cs: Log, p: TextBlockPosition, n: int) -> int
    decreases n,
{
    if n <= 0 { p.offset as int } else {
        let x = scalar_offset(cs, p, n-1);
        match cs[n-1] {
            Change::Insert { block, offset, len } if block == p.block
                && (offset < x || (offset == x && p.affinity == crate::Affinity::Downstream)) => x + len,
            Change::Delete { block, start, end } if block == p.block && start < x =>
                x - (if end < x { end as int } else { x }) + start,
            _ => x,
        }
    }
}

proof fn scalar_prefix(cs: Log, p: TextBlockPosition, n: int)
    requires text_log(cs), admissible(cs, p), 0 <= n <= cs.len(),
    ensures prefix(cs, p, n).block == p.block, prefix(cs, p, n).affinity == p.affinity,
        prefix(cs, p, n).offset == scalar_offset(cs, p, n),
    decreases n,
{
    if n > 0 {
        scalar_prefix(cs, p, n-1);
        assert(crate::remap::valid(prefix(cs, p, n-1), cs[n-1]));
    }
}

// An insertion can separate coincident cursors. A later deletion covering
// both boundaries cancels that separation, including at its right edge.
spec fn separated(cs: Log, p: TextBlockPosition, q: TextBlockPosition, n: int) -> bool
    decreases n,
{
    if n <= 0 { false } else {
        let x = scalar_offset(cs, p, n-1);
        let y = scalar_offset(cs, q, n-1);
        match cs[n-1] {
            Change::Insert { block, offset, len } if block == p.block && len > 0
                && x == offset && y == offset => true,
            Change::Delete { block, start, end } if block == p.block
                && start <= x <= end && start <= y <= end => false,
            _ => separated(cs, p, q, n-1),
        }
    }
}

spec fn reversed(cs: Log, p: TextBlockPosition, q: TextBlockPosition, n: int) -> bool {
    p.affinity == crate::Affinity::Downstream && q.affinity == crate::Affinity::Upstream
        && separated(cs, p, q, n)
}

proof fn cursor_order(cs: Log, p: TextBlockPosition, q: TextBlockPosition, n: int)
    requires p.block == q.block, p.offset <= q.offset,
        text_log(cs), admissible(cs, p), admissible(cs, q), 0 <= n <= cs.len(),
    ensures (prefix(cs, p, n).offset > prefix(cs, q, n).offset) == reversed(cs, p, q, n),
    decreases n,
{
    scalar_prefix(cs, p, n);
    scalar_prefix(cs, q, n);
    if n > 0 {
        cursor_order(cs, p, q, n-1);
        scalar_prefix(cs, p, n-1);
        scalar_prefix(cs, q, n-1);
        assert(crate::remap::valid(prefix(cs, p, n-1), cs[n-1]));
        match cs[n-1] {
            Change::Insert { .. } => {},
            Change::Delete { start, end, .. } => { assert(start <= end); },
            _ => { assert(false); },
        }
    }
}

spec fn order_matches(doc: Document, cs: Log) -> bool {
    forall|p: TextBlockPosition, q: TextBlockPosition|
        #[trigger] in_bounds(doc, p) && #[trigger] in_bounds(doc, q)
        && p.block == q.block && p.offset <= q.offset ==>
            (end(cs, p).offset > end(cs, q).offset) == reversed(cs, p, q, cs.len() as int)
}

proof fn code_cursors<H: EditHandler>(
    states: Seq<State>, edits: Batches, results: Seq<Outcome<H::Error>>, n: int,
)
    requires code_run::<H>(states, edits, results), 0 <= n <= edits.len(),
    ensures combined(results, n) == predicted_history(states[0].0, edits, n).1,
        ({
        let cs = predicted_history(states[0].0, edits, n).1;
        &&& carries(states[0], states[n], cs)
        &&& order_matches(states[0].0, cs)
        &&& states[n].1.anchor.offset == scalar_offset(cs, states[0].1.anchor, cs.len() as int)
        &&& states[n].1.focus.offset == scalar_offset(cs, states[0].1.focus, cs.len() as int)
        &&& forall|p: TextBlockPosition| #[trigger] in_bounds(states[0].0, p) ==>
            end(cs, p).offset == scalar_offset(cs, p, cs.len() as int)
    }),
{
    run_history::<H>(states, edits, results, n);
    run_summary::<H>(states, edits, results, n);
    history_records(states[0].0, edits, n);
    let cs = predicted_history(states[0].0, edits, n).1;
    assert(carries(states[0], states[n], cs));
    assert forall|p: TextBlockPosition, q: TextBlockPosition|
        #[trigger] in_bounds(states[0].0, p) && #[trigger] in_bounds(states[0].0, q)
        && p.block == q.block && p.offset <= q.offset implies
            (end(cs, p).offset > end(cs, q).offset) == reversed(cs, p, q, cs.len() as int) by {
        cursor_order(cs, p, q, cs.len() as int);
    }
    assert forall|p: TextBlockPosition| #[trigger] in_bounds(states[0].0, p) implies
        end(cs, p).offset == scalar_offset(cs, p, cs.len() as int) by {
        scalar_prefix(cs, p, cs.len() as int);
    }
}
}

use crate::plain;
verus! {
pub(crate) proof fn plain_conditions(doc: Document, es: Seq<Edit>, n: int)
    requires plain::batch(doc, es), 0 <= n <= es.len(),
    ensures !single_replace(es), eligible_wraps(doc, es), budget(es, n) == 0,
    decreases n,
{
    if n > 0 {
        plain_conditions(doc, es, n-1);
        assert(crate::wrapping::cost(es[n-1]) == 0);
    }
}

type Contents = IMap<NodeId, Seq<char>>;

spec fn accepts_text(values: Contents, es: Seq<Edit>) -> bool {
    forall|i: int| 0 <= i < es.len() ==> match insertion(#[trigger] es[i]) {
        Some((at, _)) => values.contains_key(at.block)
            && at.offset <= plain::splice(values[at.block], at.block, es, i).len(),
        _ => false,
    }
}

spec fn texts(initial: Document, batches: Batches, n: int) -> Contents
    decreases n,
{
    if n <= 0 {
        IMap::new(|id: NodeId| plain::plain(initial, id), |id: NodeId| plain::content(initial, id))
    } else {
        let prior = texts(initial, batches, n-1);
        let es = batches[n-1]@;
        if accepts_text(prior, es) {
            IMap::new(|id: NodeId| prior.contains_key(id),
                |id: NodeId| plain::splice(prior[id], id, es, es.len() as int))
        } else { prior }
    }
}

spec fn reflects(initial: Document, doc: Document, values: Contents) -> bool {
    forall|id: NodeId| #[trigger] plain::plain(initial, id) ==> {
        &&& values.contains_key(id)
        &&& plain::plain(doc, id)
        &&& plain::leaf(doc, id) == plain::leaf(initial, id)
        &&& plain::metadata(initial, doc, id)
        &&& plain::content(doc, id) == values[id]
    }
}

// Only the downstream end of inline code switches to a new sibling.
// Determine this boundary from predicted text, including earlier batches.
spec fn direct_inputs(initial: Document, values: Contents, es: Seq<Edit>) -> bool {
    forall|i: int| 0 <= i < es.len() ==> match #[trigger] es[i] {
        Edit::InsertText { at, .. } => plain::plain(initial, at.block) && values.contains_key(at.block)
            && (plain::inline_code(initial, at.block) && at.affinity == crate::Affinity::Downstream
                ==> at.offset != plain::splice(values[at.block], at.block, es, i).len()),
        Edit::InsertHardBreak(at) => code_node(initial, at.block),
        _ => false,
    }
}

proof fn plain_call(initial: Document, doc: Document, values: Contents, es: Seq<Edit>)
    requires reflects(initial, doc, values), direct_inputs(initial, values, es),
    ensures plain::batch(doc, es), plain::valid(doc, es) == accepts_text(values, es),
        budget(es, es.len() as int) == 0, !single_replace(es),
{
    assert forall|i: int| 0 <= i < es.len() implies match insertion(#[trigger] es[i]) {
        Some((at, _)) => plain::plain(doc, at.block) && values.contains_key(at.block)
            && (es[i] is InsertHardBreak ==> code_node(doc, at.block))
            && plain::content(doc, at.block) == values[at.block]
            && (plain::inline_code(doc, at.block) && at.affinity == crate::Affinity::Downstream
                ==> at.offset != plain::expected(doc, at.block, es, i).len()),
        _ => false,
    } by {
        if let Some((at, _)) = insertion(es[i]) { assert(plain::plain(initial, at.block)); }
    }
    plain_conditions(doc, es, es.len() as int);
}

spec fn predicted_log(initial: Document, edits: Batches, n: int) -> Log
    decreases n,
{
    if n <= 0 { seq![] } else {
        let es = edits[n-1]@;
        let prior = predicted_log(initial, edits, n-1);
        if accepts_text(texts(initial, edits, n-1), es) {
            prior + plain::log(es, es.len() as int)
        } else { prior }
    }
}

proof fn plain_kinds(a: Document, b: Document, values: Contents, k: u64)
    requires plain::frame(a, b), reflects(a, b, values), a.arena.nodes@.contains_key(k),
    ensures ({
        let x = a.arena.nodes@[k].kind;
        let y = b.arena.nodes@[k].kind;
        &&& (x is CodeBlock) == (y is CodeBlock)
        &&& (x is Text) == (y is Text)
        &&& (x is Code) == (y is Code)
        &&& crate::wrap::inline_block(x) == crate::wrap::inline_block(y)
    }),
{
    if a.arena.nodes@[k].kind != b.arena.nodes@[k].kind {
        let id = choose|id: NodeId| plain::plain(a, id) && #[trigger] plain::leaf(a, id).0 == k;
        assert(plain::metadata(a, b, id));
    }
}

proof fn plain_compose(a: Document, b: Document, c: Document, values: Contents)
    requires plain::frame(a, b), reflects(a, b, values), plain::frame(b, c),
    ensures plain::frame(a, c),
{
    crate::mixed::compose_shape(a, b, c);
    assert forall|k: u64| #[trigger] a.arena.nodes@.contains_key(k) implies
        a.arena.nodes@[k].kind == c.arena.nodes@[k].kind
        || exists|id: NodeId| plain::plain(a, id) && #[trigger] plain::leaf(a, id).0 == k by {
        assert(b.arena.nodes@.contains_key(k));
        if b.arena.nodes@[k].kind != c.arena.nodes@[k].kind {
            let id = choose|id: NodeId| plain::plain(b, id) && #[trigger] plain::leaf(b, id).0 == k;
            plain_kinds(a, b, values, id.0);
            plain_kinds(a, b, values, k);
            assert(plain::plain(a, id));
            assert(plain::leaf(a, id).0 == k);
        }
    }
}

#[verifier::rlimit(30)]
#[verifier::spinoff_prover]
proof fn plain_sequence<H: EditHandler>(
    states: Seq<State>, edits: Batches, results: Seq<Outcome<H::Error>>, n: int,
)
    requires
        n < states.len(), n <= results.len(),
        0 <= n <= edits.len(), ready(states[0]),
        forall|i: int| 0 <= i < edits.len() ==>
            direct_inputs(states[0].0, texts(states[0].0, edits, i), #[trigger] edits[i]@),
        forall|i: int| 0 <= i < n ==>
            invoke::<H>.ensures((states[i], edits[i]), (states[i+1], #[trigger] results[i])),
    ensures
        plain::frame(states[0].0, states[n].0),
        states[n].0.arena.next_id == states[0].0.arena.next_id,
        carries(states[0], states[n], combined(results, n)),
        combined(results, n) == predicted_log(states[0].0, edits, n),
        reflects(states[0].0, states[n].0, texts(states[0].0, edits, n)),
        forall|i: int| 0 <= i < n ==> (#[trigger] results[i]).is_ok()
            == accepts_text(texts(states[0].0, edits, i), edits[i]@),
        forall|i: int| 0 <= i < n && (#[trigger] results[i]).is_err() ==> states[i+1] == states[i],
    decreases n,
{
    hide(crate::mixed::exact_result);
    hide(crate::mixed::batch_targets);
    hide(plain::batch);
    hide(plain::log);
    hide(plain::valid);
    hide(plain::splice);
    hide(accepts_text);
    hide(direct_inputs);
    hide(plain::plain);
    hide(plain::content);
    hide(plain::leaf);
    hide(crate::mixed::code_result);
    hide(crate::mixed::supported);
    hide(crate::mixed::available);
    hide(crate::initial::effect);
    hide(eligible_wraps);
    hide(sound);
    hide(budget);
    hide(code_batch);
    hide(code_fits);
    hide(crate::initial::sufficient);
    hide(crate::mixed::offsets_ok);
    if n == 0 {
        assert(plain::frame(states[0].0, states[0].0));
    } else {
        let i = n-1;
        plain_sequence::<H>(states, edits, results, i);
        let initial = states[0].0;
        let prior = texts(initial, edits, i);
        let es = edits[i]@;
        plain_call(initial, states[i].0, prior, es);
        assert(invoke::<H>.requires((states[i], edits[i])));
        assert(invoke::<H>.ensures((states[i], edits[i]), (states[n], results[i])));
        assert(results[i].is_ok() == accepts_text(prior, es));
        compose(states[0], states[i], states[n], combined(results, i), records(results[i]));
        if results[i].is_err() {
            assert(combined(results, n) =~= combined(results, i));
        } else {
            plain_compose(initial, states[i].0, states[n].0, prior);
            assert(records(results[i]) == plain::log(es, es.len() as int));
        }
        let next = texts(initial, edits, n);
        assert forall|id: NodeId| #[trigger] plain::plain(initial, id) implies {
            &&& next.contains_key(id)
            &&& plain::plain(states[n].0, id)
            &&& plain::leaf(states[n].0, id) == plain::leaf(initial, id)
            &&& plain::metadata(initial, states[n].0, id)
            &&& plain::content(states[n].0, id) == next[id]
        } by {
            assert(plain::plain(states[i].0, id));
        }
    }
}
}

verus! {
// Compute the offset in mathematical integers without reading ChangeSet.
spec fn moved(block: NodeId, affinity: crate::Affinity, start: nat, es: Seq<Edit>, n: int) -> nat
    decreases n,
{
    if n <= 0 { start } else {
        let x = moved(block, affinity, start, es, n-1);
        match insertion(es[n-1]) {
            Some((at, input)) if block == at.block && (x > at.offset
                || (x == at.offset && affinity == crate::Affinity::Downstream)) => x + input.len(),
            _ => x,
        }
    }
}

proof fn move_batch(p: TextBlockPosition, es: Seq<Edit>, n: int)
    requires 0 <= n <= es.len(), plain::sized(es, n), admissible(plain::log(es, n), p),
    ensures end(plain::log(es, n), p).offset == moved(p.block, p.affinity, p.offset as nat, es, n),
        end(plain::log(es, n), p).block == p.block, end(plain::log(es, n), p).affinity == p.affinity,
    decreases n,
{
    if n > 0 {
        let prior = plain::log(es, n-1);
        let all = plain::log(es, n);
        let (at, input) = insertion(es[n-1]).unwrap();
        let c = Change::Insert { block: at.block, offset: at.offset, len: input.len() as usize };
        let tail = if input.len() == 0 { seq![] } else { seq![c] };
        assert(input.len() <= usize::MAX);
        assert(all =~= prior + tail);
        assert forall|i: int| 0 <= i < prior.len() implies
            #[trigger] crate::remap::valid(prefix(prior, p, i), prior[i]) by {
            left(prior, tail, p, i);
            assert(crate::remap::valid(prefix(all, p, i), all[i]));
        }
        move_batch(p, es, n-1);
        left(prior, tail, p, prior.len() as int);
        if input.len() > 0 {
            assert(all[prior.len() as int] == c);
            assert(crate::remap::valid(prefix(all, p, prior.len() as int), c));
        } else {
            assert(all =~= prior);
        }
    }
}

spec fn predicted_offset(initial: Document, p: TextBlockPosition, edits: Batches, n: int) -> nat
    decreases n,
{
    if n <= 0 { p.offset as nat } else {
        let x = predicted_offset(initial, p, edits, n-1);
        let es = edits[n-1]@;
        if accepts_text(texts(initial, edits, n-1), es) { moved(p.block, p.affinity, x, es, es.len() as int) }
        else { x }
    }
}

#[verifier::spinoff_prover]
proof fn cursor_sequence<H: EditHandler>(
    states: Seq<State>, edits: Batches, results: Seq<Outcome<H::Error>>, n: int, p: TextBlockPosition,
)
    requires
        states.len() == edits.len()+1, results.len() == edits.len(),
        0 <= n <= edits.len(), ready(states[0]), in_bounds(states[0].0, p),
        forall|i: int| 0 <= i < edits.len() ==>
            direct_inputs(states[0].0, texts(states[0].0, edits, i), #[trigger] edits[i]@),
        forall|i: int| 0 <= i < edits.len() ==>
            invoke::<H>.ensures((states[i], edits[i]), (states[i+1], #[trigger] results[i])),
    ensures ({
        let q = end(combined(results, n), p);
        &&& q.offset == predicted_offset(states[0].0, p, edits, n)
        &&& in_bounds(states[n].0, q) && q.block == p.block && q.affinity == p.affinity
        &&& p == states[0].1.anchor ==> q == states[n].1.anchor
        &&& p == states[0].1.focus ==> q == states[n].1.focus
    }),
    decreases n,
{
    hide(direct_inputs);
    hide(accepts_text);
    hide(plain::batch);
    hide(plain::valid);
    hide(plain::log);
    hide(crate::mixed::exact_result);
    hide(crate::mixed::batch_targets);
    hide(crate::mixed::code_result);
    hide(code_batch);
    hide(code_fits);
    hide(crate::mixed::supported);
    hide(crate::mixed::offsets_ok);
    plain_sequence::<H>(states, edits, results, n);
    if n > 0 {
        let i = n-1;
        cursor_sequence::<H>(states, edits, results, i, p);
        plain_sequence::<H>(states, edits, results, i);
        let es = edits[i]@;
        let x = combined(results, i);
        let y = records(results[i]);
        let q = end(x, p);
        plain_call(states[0].0, states[i].0, texts(states[0].0, edits, i), es);
        assert(invoke::<H>.requires((states[i], edits[i])));
        assert(invoke::<H>.ensures((states[i], edits[i]), (states[n], results[i])));
        right(x, y, p, y.len() as int);
        if results[i].is_ok() {
            assert(plain::sized(es, es.len() as int));
            assert(admissible(y, q));
            move_batch(q, es, es.len() as int);
        } else {
            assert(y.len() == 0);
        }
    }
}
}

// Two tracked selections can observe the same edits independently.
verus! {
#[verifier::prophetic]
spec fn code_run<H: EditHandler>(
    states: Seq<State>, edits: Batches, results: Seq<Outcome<H::Error>>,
) -> bool {
    &&& states.len() == edits.len()+1 && results.len() == edits.len()
    &&& ready(states[0])
    &&& forall|i: int| 0 <= i < edits.len() ==> {
        let es = #[trigger] edits[i]@;
        let doc = states[0].0;
        &&& planned(predicted(doc, edits, i), es)
        &&& doc.arena.next_id + predicted_ids(doc, edits, i) + budget(es, es.len() as int) <= u64::MAX
    }
    &&& forall|i: int| 0 <= i < edits.len() ==>
        invoke::<H>.ensures((states[i], edits[i]), (states[i+1], #[trigger] results[i]))
}

pub(crate) open spec fn same_value(a: Document, b: Document, k: u64) -> bool {
    match (a.arena.nodes@[k].kind, b.arena.nodes@[k].kind) {
        (crate::NodeKind::CodeBlock(x), crate::NodeKind::CodeBlock(y)) =>
            x.language == y.language && x.code@ == y.code@,
        (x, y) => x == y,
    }
}

pub(crate) open spec fn same_document(a: Document, b: Document) -> bool {
    &&& a.arena.next_id == b.arena.next_id
    &&& crate::mixed::same_shape(a, b)
    &&& forall|k: u64| #[trigger] a.arena.nodes@.contains_key(k) ==> same_value(a, b, k)
}

proof fn allocation_batch(doc: Document, edits: Batches, n: int, offset: int) -> (i: int)
    requires 0 <= n <= edits.len(), 0 <= offset < predicted_ids(doc, edits, n),
    ensures 0 <= i < n, succeeds(doc, edits, i),
        predicted_ids(doc, edits, i) <= offset
            < predicted_ids(doc, edits, i) + budget(edits[i]@, edits[i].len() as int),
    decreases n,
{
    hide(succeeds);
    if offset < predicted_ids(doc, edits, n-1) {
        allocation_batch(doc, edits, n-1, offset)
    } else {
        prediction_step(doc, edits, n-1);
        n-1
    }
}

proof fn compare_fresh(a: Document, b: Document, k: u64, es: Seq<Edit>, j: int, base: int)
    requires 0 <= j < es.len(), 0 <= base, base + budget(es, es.len() as int) <= u64::MAX,
        base + budget(es, j) <= k < base + budget(es, j) + crate::wrapping::cost(es[j]),
        crate::mixed::created(a, es[j], base + budget(es, j)),
        crate::mixed::created(b, es[j], base + budget(es, j)),
    ensures same_value(a, b, k), b.arena.nodes@.contains_key(k),
{
    crate::wrapping::monotone(es, j+1, es.len() as int);
    assert(budget(es, j+1) == budget(es, j) + crate::wrapping::cost(es[j]));
    match es[j] {
        Edit::WrapInQuote(_) => {},
        Edit::WrapInList { .. } => {},
        _ => { assert(false); },
    }
}

proof fn compare_original(doc: Document, a: Document, b: Document, k: u64)
    requires doc.arena.nodes@.contains_key(k), crate::mixed::kept(doc, a, k),
        crate::mixed::kept(doc, b, k),
        code_node(doc, NodeId(k)) ==> crate::plain::content(a, NodeId(k)) == crate::plain::content(b, NodeId(k)),
    ensures same_value(a, b, k),
{
    if code_node(doc, NodeId(k)) {
        assert(code_node(a, NodeId(k)));
        assert(code_node(b, NodeId(k)));
    }
}

proof fn compare_tail(prior: Log, a: Log, b: Log)
    requires prior + a == prior + b,
    ensures a == b,
{
    assert((prior + a).len() == prior.len() + a.len());
    assert((prior + b).len() == prior.len() + b.len());
    assert(a.len() == b.len());
    assert forall|i: int| 0 <= i < a.len() implies #[trigger] a[i] == b[i] by {
        assert((prior + a)[prior.len()+i] == a[i]);
        assert((prior + b)[prior.len()+i] == b[i]);
    }
    assert(a =~= b);
}

proof fn run_summary<H: EditHandler>(
    xs: Seq<State>, edits: Batches, rx: Seq<Outcome<H::Error>>, n: int,
)
    requires code_run::<H>(xs, edits, rx), 0 <= n <= edits.len(),
    ensures ({
        let doc = xs[0].0;
        let a = xs[n].0;
        &&& carries(xs[0], xs[n], combined(rx, n))
        &&& crate::mixed::allocated(doc, a)
        &&& crate::mixed::preserves_kinds(doc, a)
        &&& a.arena.next_id == doc.arena.next_id + predicted_ids(doc, edits, n)
        &&& crate::order::order(a) == predicted_order(doc, edits, n)
        &&& crate::mixed::parents(a) == predicted_parents(doc, edits, n)
        &&& forall|i: int| 0 <= i < n ==> (#[trigger] rx[i]).is_ok() == succeeds(doc, edits, i)
    }),
{
    predict_sequence::<H>(xs, edits, rx, n);
}

proof fn run_text<H: EditHandler>(
    xs: Seq<State>, edits: Batches, rx: Seq<Outcome<H::Error>>, n: int, id: NodeId,
)
    requires code_run::<H>(xs, edits, rx), 0 <= n <= edits.len(), code_node(xs[0].0, id),
    ensures crate::plain::content(xs[n].0, id) == predicted_history(xs[0].0, edits, n).0[id],
        combined(rx, n) == predicted_history(xs[0].0, edits, n).1,
{
    exact_sequence::<H>(xs, edits, rx, n, id);
}

proof fn run_wrapper<H: EditHandler>(
    xs: Seq<State>, edits: Batches, rx: Seq<Outcome<H::Error>>, n: int, i: int, j: int,
)
    requires code_run::<H>(xs, edits, rx), 0 <= i < n <= edits.len(),
        0 <= j < edits[i]@.len(), succeeds(xs[0].0, edits, i),
    ensures ({
        let base = xs[0].0.arena.next_id + predicted_ids(xs[0].0, edits, i);
        &&& base + budget(edits[i]@, edits[i].len() as int) <= u64::MAX
        &&& crate::mixed::created(xs[n].0, edits[i]@[j], base + budget(edits[i]@, j))
    }),
{
    wrapper_ids::<H>(xs, edits, rx, n, i, j);
}

// The second observation can be later, including after more children
// have been appended to a list allocated before the first observation.
proof fn compare_wrapper<H: EditHandler, G: EditHandler>(
    xs: Seq<State>, ys: Seq<State>, edits: Batches, rx: Seq<Outcome<H::Error>>,
    ry: Seq<Outcome<G::Error>>, start: int, n: int, k: u64,
)
    requires code_run::<H>(xs, edits, rx), code_run::<G>(ys, edits, ry),
        xs[0].0 == ys[0].0, 0 <= start <= n <= edits.len(),
        !xs[0].0.arena.nodes@.contains_key(k), xs[start].0.arena.nodes@.contains_key(k),
    ensures ys[n].0.arena.nodes@.contains_key(k), same_value(xs[start].0, ys[n].0, k),
{
    hide(code_run);
    hide(crate::mixed::created);
    hide(budget);
    hide(succeeds);
    hide(predicted_ids);
    let doc = xs[0].0;
    run_summary::<H>(xs, edits, rx, start);
    let offset = k - doc.arena.next_id;
    let i = allocation_batch(doc, edits, start, offset);
    let es = edits[i]@;
    let base = doc.arena.next_id + predicted_ids(doc, edits, i);
    let j = crate::mixed::allocation_index(es, es.len() as int, k - base);
    run_wrapper::<H>(xs, edits, rx, start, i, j);
    run_wrapper::<G>(ys, edits, ry, n, i, j);
    assert(base + budget(es, es.len() as int) <= u64::MAX);
    compare_fresh(xs[start].0, ys[n].0, k, es, j, base);
}

#[verifier::spinoff_prover]
proof fn compare_node<H: EditHandler, G: EditHandler>(
    xs: Seq<State>, ys: Seq<State>, edits: Batches, rx: Seq<Outcome<H::Error>>,
    ry: Seq<Outcome<G::Error>>, n: int, k: u64,
)
    requires code_run::<H>(xs, edits, rx), code_run::<G>(ys, edits, ry),
        xs[0].0 == ys[0].0, 0 <= n <= edits.len(), xs[n].0.arena.nodes@.contains_key(k),
    ensures same_value(xs[n].0, ys[n].0, k),
{
    hide(crate::mixed::created);
    hide(crate::mixed::kept);
    hide(crate::plain::content);
    hide(same_value);
    hide(budget);
    hide(code_run);
    hide(predicted_history);
    hide(predicted_order);
    hide(predicted_parents);
    hide(planned);
    hide(succeeds);
    hide(predicted_ids);
    hide(crate::mixed::code_history);
    hide(crate::mixed::code_result);
    let doc = xs[0].0;
    let a = xs[n].0;
    let b = ys[n].0;
    run_summary::<H>(xs, edits, rx, n);
    run_summary::<G>(ys, edits, ry, n);
    if doc.arena.nodes@.contains_key(k) {
        assert(crate::mixed::kept(doc, a, k));
        assert(crate::mixed::kept(doc, b, k));
        if code_node(doc, NodeId(k)) {
            run_text::<H>(xs, edits, rx, n, NodeId(k));
            run_text::<G>(ys, edits, ry, n, NodeId(k));
            assert(crate::plain::content(a, NodeId(k)) == crate::plain::content(b, NodeId(k)));
        }
        compare_original(doc, a, b, k);
    } else {
        compare_wrapper::<H, G>(xs, ys, edits, rx, ry, n, n, k);
    }
}

proof fn compare_shape(a: Document, b: Document)
    requires sound(a), sound(b), crate::order::order(a) == crate::order::order(b),
        crate::mixed::parents(a) == crate::mixed::parents(b),
    ensures crate::mixed::same_shape(a, b),
{
    let m = a.arena.nodes@;
    let n = b.arena.nodes@;
    assert(crate::order::order(a)[None] == crate::order::order(b)[None]);
    assert(m.dom() == n.dom());
    assert forall|k: u64| #[trigger] m.contains_key(k) implies
        n[k].id == m[k].id && n[k].parent == m[k].parent && n[k].children@ == m[k].children@ by {
        let p = Some(NodeId(k));
        assert(crate::order::order(a)[p] == crate::order::order(b)[p]);
        assert(crate::mixed::parents(a)[k] == crate::mixed::parents(b)[k]);
        assert(n.contains_key(k));
    }
}

proof fn wrap_history(v: crate::mixed::Texts, es: Seq<Edit>, n: int)
    requires crate::mixed::wraps(es), 0 <= n <= es.len(),
    ensures crate::mixed::code_history(v, es, n).1 == seq![],
    decreases n,
{
    if n > 0 {
        wrap_history(v, es, n-1);
        assert(only_wrap(es[n-1]));
        assert(crate::mixed::code_delta(es[n-1]) == seq![]);
        assert(crate::mixed::code_history(v, es, n).1 =~= seq![]);
    }
}

proof fn no_code_batches<H: EditHandler>(
    xs: Seq<State>, edits: Batches, rx: Seq<Outcome<H::Error>>, n: int,
)
    requires code_run::<H>(xs, edits, rx), 0 <= n <= edits.len(),
        forall|id: NodeId| !#[trigger] code_node(xs[0].0, id),
    ensures combined(rx, n) == seq![], predicted_history(xs[0].0, edits, n).1 == seq![],
        forall|id: NodeId| !#[trigger] predicted(xs[0].0, edits, n).contains_key(id),
    decreases n,
{
    hide(succeeds);
    hide(plain::result);
    hide(plain::batch);
    hide(crate::mixed::code_result);
    hide(crate::mixed::exact_result);
    hide(crate::initial::effect);
    hide(code_batch);
    hide(code_fits);
    hide(sound);
    hide(code_node);
    if n > 0 {
        let i = n-1;
        no_code_batches::<H>(xs, edits, rx, i);
        let es = edits[i]@;
        let w = predicted(xs[0].0, edits, i);
        assert(planned(w, es));
        assert forall|j: int| 0 <= j < es.len() implies only_wrap(#[trigger] es[j]) by {
            if let Some((at, _)) = insertion(es[j]) {
                assert(!w.contains_key(at.block));
            } else {
                match es[j] {
                    Edit::ReplaceNodeText { node, .. } => { assert(!w.contains_key(node)); },
                    Edit::Delete(span) => { assert(!w.contains_key(span.anchor.block)); },
                    _ => {},
                }
            }
        }
        assert(crate::mixed::wraps(es));
        wrap_history(predicted_history(xs[0].0, edits, i).0, es, es.len() as int);
        assert(predicted_history(xs[0].0, edits, n).1 =~= seq![]);
        assert(invoke::<H>.ensures((xs[i], edits[i]), (xs[n], rx[i])));
        assert(records(rx[i]) =~= seq![]);
        assert(combined(rx, n) =~= seq![]);
    }
}

proof fn run_history<H: EditHandler>(
    xs: Seq<State>, edits: Batches, rx: Seq<Outcome<H::Error>>, n: int,
)
    requires code_run::<H>(xs, edits, rx), 0 <= n <= edits.len(),
    ensures combined(rx, n) == predicted_history(xs[0].0, edits, n).1,
        (forall|id: NodeId| !#[trigger] code_node(xs[0].0, id)) ==> {
            &&& xs[n].1 == xs[0].1
            &&& forall|p: TextBlockPosition| #[trigger] in_bounds(xs[0].0, p) ==>
                in_bounds(xs[n].0, p) && end(combined(rx, n), p) == p
        },
{
    hide(code_run);
    if exists|id: NodeId| code_node(xs[0].0, id) {
        let id = choose|id: NodeId| code_node(xs[0].0, id);
        run_text::<H>(xs, edits, rx, n, id);
    } else {
        no_code_batches::<H>(xs, edits, rx, n);
        run_summary::<H>(xs, edits, rx, n);
    }
}

#[verifier::spinoff_prover]
proof fn compare_runs<H: EditHandler, G: EditHandler>(
    xs: Seq<State>, ys: Seq<State>, edits: Batches, rx: Seq<Outcome<H::Error>>,
    ry: Seq<Outcome<G::Error>>, n: int,
)
    requires code_run::<H>(xs, edits, rx), code_run::<G>(ys, edits, ry),
        xs[0].0 == ys[0].0, 0 <= n <= edits.len(),
    ensures
        same_document(xs[n].0, ys[n].0),
        combined(rx, n) == combined(ry, n),
        carries(xs[0], xs[n], combined(rx, n)), carries(ys[0], ys[n], combined(rx, n)),
        xs[0].1 == ys[0].1 ==> xs[n].1 == ys[n].1,
        forall|i: int| 0 <= i < n ==> (#[trigger] rx[i]).is_ok() == ry[i].is_ok()
            && records(rx[i]) == records(ry[i]),
{
    hide(code_run);
    hide(predicted_history);
    hide(predicted_order);
    hide(predicted_parents);
    hide(planned);
    hide(succeeds);
    hide(predicted_ids);
    hide(budget);
    hide(crate::mixed::parents);
    hide(crate::order::order);
    hide(crate::mixed::same_shape);
    hide(crate::mixed::code_result);
    hide(sound);
    run_summary::<H>(xs, edits, rx, n);
    run_summary::<G>(ys, edits, ry, n);
    run_history::<H>(xs, edits, rx, n);
    run_history::<G>(ys, edits, ry, n);
    compare_shape(xs[n].0, ys[n].0);
    assert forall|k: u64| #[trigger] xs[n].0.arena.nodes@.contains_key(k) implies
        same_value(xs[n].0, ys[n].0, k) by {
        compare_node::<H, G>(xs, ys, edits, rx, ry, n, k);
    }
    assert forall|i: int| 0 <= i < n implies (#[trigger] rx[i]).is_ok() == ry[i].is_ok()
        && records(rx[i]) == records(ry[i]) by {
        run_history::<H>(xs, edits, rx, i);
        run_history::<G>(ys, edits, ry, i);
        run_history::<H>(xs, edits, rx, i+1);
        run_history::<G>(ys, edits, ry, i+1);
        let prior = combined(rx, i);
        assert(prior + records(rx[i]) == prior + records(ry[i]));
        compare_tail(prior, records(rx[i]), records(ry[i]));
    }
}
}

verus! {
pub(crate) open spec fn skips_block(es: Seq<Edit>, id: NodeId) -> bool {
    forall|j: int| 0 <= j < es.len() ==> match insertion(#[trigger] es[j]) {
        Some((at, _)) => at.block != id,
        None => match es[j] {
            Edit::ReplaceNodeText { node, .. } => node != id,
            Edit::Delete(span) => span.anchor.block != id,
            _ => true,
        },
    }
}

spec fn unrelated(c: Change, id: NodeId) -> bool {
    match c {
        Change::Insert { block, .. } | Change::Delete { block, .. } => block != id,
        _ => false,
    }
}

spec fn skips_log(cs: Log, id: NodeId) -> bool {
    forall|i: int| 0 <= i < cs.len() ==> unrelated(#[trigger] cs[i], id)
}

proof fn append_skipped(a: Log, b: Log, id: NodeId)
    requires skips_log(a, id), skips_log(b, id),
    ensures skips_log(a + b, id),
{
    assert forall|i: int| 0 <= i < (a+b).len() implies unrelated(#[trigger] (a+b)[i], id) by {
        if i < a.len() { assert((a+b)[i] == a[i]); }
        else { assert((a+b)[i] == b[i-a.len()]); }
    }
}

proof fn skipped_batch(v: crate::mixed::Texts, es: Seq<Edit>, n: int, id: NodeId)
    requires 0 <= n <= es.len(), skips_block(es, id),
    ensures skips_log(crate::mixed::code_history(v, es, n).1, id),
    decreases n,
{
    if n > 0 {
        skipped_batch(v, es, n-1, id);
        let (prior, log) = crate::mixed::code_history(v, es, n-1);
        let delta = match es[n-1] {
            Edit::ReplaceNodeText { node, text } => crate::replacement::log(node, prior[node], text@),
            _ => crate::mixed::code_delta(es[n-1]),
        };
        assert forall|i: int| 0 <= i < delta.len() implies unrelated(#[trigger] delta[i], id) by {
            assert(i == 0 || i == 1);
        }
        append_skipped(log, delta, id);
    }
}

proof fn skipped_history(doc: Document, edits: Batches, n: int, id: NodeId)
    requires 0 <= n <= edits.len(),
        forall|i: int| 0 <= i < n ==> planned(predicted(doc, edits, i), #[trigger] edits[i]@),
        code_node(doc, id) ==> forall|i: int| 0 <= i < n && succeeds(doc, edits, i)
            ==> skips_block(#[trigger] edits[i]@, id),
    ensures skips_log(predicted_history(doc, edits, n).1, id),
        !code_node(doc, id) ==> !predicted(doc, edits, n).contains_key(id),
    decreases n,
{
    hide(succeeds);
    hide(code_node);
    if n > 0 {
        let i = n-1;
        skipped_history(doc, edits, i, id);
        let es = edits[i]@;
        if succeeds(doc, edits, i) {
            if !code_node(doc, id) {
                assert(planned(predicted(doc, edits, i), es));
                assert(skips_block(es, id));
            }
            let prior = predicted_history(doc, edits, i);
            skipped_batch(prior.0, es, es.len() as int, id);
            append_skipped(prior.1, crate::mixed::code_history(prior.0, es, es.len() as int).1, id);
        }
    }
}

proof fn skipped_prefix(cs: Log, p: TextBlockPosition, j: int)
    requires 0 <= j <= cs.len(), skips_log(cs, p.block),
    ensures prefix(cs, p, j) == p,
    decreases j,
{
    if j > 0 {
        skipped_prefix(cs, p, j-1);
        assert(unrelated(cs[j-1], p.block));
    }
}

proof fn untouched_cursor<H: EditHandler>(
    xs: Seq<State>, edits: Batches, rx: Seq<Outcome<H::Error>>, n: int, p: TextBlockPosition,
)
    requires code_run::<H>(xs, edits, rx), 0 <= n <= edits.len(), in_bounds(xs[0].0, p),
        code_node(xs[0].0, p.block) ==> forall|i: int| 0 <= i < n && rx[i].is_ok()
            ==> skips_block(#[trigger] edits[i]@, p.block),
    ensures in_bounds(xs[n].0, p), end(combined(rx, n), p) == p,
        forall|j: int| 0 <= j <= combined(rx, n).len() ==>
            #[trigger] prefix(combined(rx, n), p, j) == p,
{
    hide(succeeds);
    hide(planned);
    hide(skips_block);
    run_summary::<H>(xs, edits, rx, n);
    run_history::<H>(xs, edits, rx, n);
    skipped_history(xs[0].0, edits, n, p.block);
    let cs = combined(rx, n);
    assert forall|j: int| 0 <= j <= cs.len() implies #[trigger] prefix(cs, p, j) == p by {
        skipped_prefix(cs, p, j);
    }
}
}

verus! {
// A protected interval may start after earlier edits to this same block.
pub(crate) proof fn unchanged_splices(v: crate::mixed::Texts, es: Seq<Edit>, n: int, id: NodeId)
    requires 0 <= n <= es.len(), skips_block(es, id), v.contains_key(id),
    ensures crate::mixed::code_history(v, es, n).0.contains_key(id),
        crate::mixed::code_history(v, es, n).0[id] == v[id],
    decreases n,
{
    if n > 0 {
        unchanged_splices(v, es, n-1, id);
        assert(crate::mixed::code_splice(v[id], id, es[n-1]) == v[id]);
    }
}

proof fn unchanged_interval(doc: Document, edits: Batches, start: int, n: int, id: NodeId)
    requires 0 <= start <= n <= edits.len(),
        predicted_history(doc, edits, start).0.contains_key(id),
        forall|i: int| start <= i < n && succeeds(doc, edits, i)
            ==> skips_block(#[trigger] edits[i]@, id),
    ensures predicted_history(doc, edits, n).0.contains_key(id),
        predicted_history(doc, edits, n).0[id] == predicted_history(doc, edits, start).0[id],
    decreases n-start,
{
    hide(succeeds);
    hide(skips_block);
    if start < n {
        unchanged_interval(doc, edits, start, n-1, id);
        if succeeds(doc, edits, n-1) {
            let es = edits[n-1]@;
            unchanged_splices(predicted_history(doc, edits, n-1).0, es, es.len() as int, id);
        }
    }
}

#[verifier::spinoff_prover]
proof fn untouched_value<H: EditHandler>(
    xs: Seq<State>, edits: Batches, rx: Seq<Outcome<H::Error>>, start: int, n: int, k: u64,
)
    requires code_run::<H>(xs, edits, rx), 0 <= start <= n <= edits.len(),
        xs[start].0.arena.nodes@.contains_key(k),
        code_node(xs[0].0, NodeId(k)) ==> forall|i: int| start <= i < n && rx[i].is_ok()
            ==> skips_block(#[trigger] edits[i]@, NodeId(k)),
    ensures xs[n].0.arena.nodes@.contains_key(k),
        same_value(xs[start].0, xs[n].0, k),
{
    hide(succeeds);
    hide(skips_block);
    hide(planned);
    hide(crate::mixed::code_history);
    let id = NodeId(k);
    let doc = xs[0].0;
    if !doc.arena.nodes@.contains_key(k) {
        compare_wrapper::<H, H>(xs, xs, edits, rx, rx, start, n, k);
        return;
    }
    run_summary::<H>(xs, edits, rx, start);
    run_summary::<H>(xs, edits, rx, n);
    if code_node(doc, id) {
        exact_sequence::<H>(xs, edits, rx, start, id);
        run_text::<H>(xs, edits, rx, n, id);
        assert(predicted_history(doc, edits, start).0.contains_key(id));
        unchanged_interval(doc, edits, start, n, id);
    }
    compare_original(doc, xs[start].0, xs[n].0, k);
}
}

verus! {
proof fn id_growth(doc: Document, edits: Batches, start: int, n: int)
    requires 0 <= start <= n <= edits.len(),
    ensures predicted_ids(doc, edits, start) <= predicted_ids(doc, edits, n),
    decreases n-start,
{
    hide(succeeds);
    if start < n {
        id_growth(doc, edits, start, n-1);
    }
}

proof fn interval_ids<H: EditHandler>(
    xs: Seq<State>, edits: Batches, rx: Seq<Outcome<H::Error>>, start: int, n: int,
)
    requires code_run::<H>(xs, edits, rx), 0 <= start <= n <= edits.len(),
    ensures crate::mixed::allocated(xs[start].0, xs[n].0),
        forall|k: u64| (#[trigger] xs[n].0.arena.nodes@.contains_key(k)
            && !xs[start].0.arena.nodes@.contains_key(k))
            == (xs[start].0.arena.next_id <= k < xs[n].0.arena.next_id),
{
    hide(code_run);
    hide(predicted_ids);
    let doc = xs[0].0;
    let a = xs[start].0;
    let b = xs[n].0;
    run_summary::<H>(xs, edits, rx, start);
    run_summary::<H>(xs, edits, rx, n);
    id_growth(doc, edits, start, n);
    assert forall|k: u64| #[trigger] b.arena.nodes@.contains_key(k) ==
        (a.arena.nodes@.contains_key(k) || a.arena.next_id <= k < b.arena.next_id) by {
        assert(a.arena.nodes@.contains_key(k) == (doc.arena.nodes@.contains_key(k)
            || doc.arena.next_id <= k < a.arena.next_id));
    }
}

// Identify the unique committing transaction even if earlier failed attempts
// provisionally used the same ID.
proof fn issued_by<H: EditHandler>(
    xs: Seq<State>, edits: Batches, rx: Seq<Outcome<H::Error>>, start: int, n: int, k: u64,
) -> (i: int)
    requires code_run::<H>(xs, edits, rx), 0 <= start <= n <= edits.len(),
        !xs[start].0.arena.nodes@.contains_key(k), xs[n].0.arena.nodes@.contains_key(k),
    ensures start <= i < n, rx[i].is_ok(),
        xs[i].0.arena.next_id <= k < xs[i+1].0.arena.next_id,
        forall|j: int| 0 <= j <= edits.len() ==>
            (#[trigger] xs[j].0.arena.nodes@.contains_key(k) == (i < j)),
{
    hide(code_run);
    hide(predicted_ids);
    hide(succeeds);
    let doc = xs[0].0;
    interval_ids::<H>(xs, edits, rx, start, n);
    run_summary::<H>(xs, edits, rx, n);
    run_summary::<H>(xs, edits, rx, start);
    let i = allocation_batch(doc, edits, n, k - doc.arena.next_id);
    prediction_step(doc, edits, i);
    run_summary::<H>(xs, edits, rx, i);
    run_summary::<H>(xs, edits, rx, i+1);
    if i < start {
        id_growth(doc, edits, i+1, start);
        assert(false);
    }
    interval_ids::<H>(xs, edits, rx, i, i+1);
    assert(xs[i].0.arena.next_id <= k < xs[i+1].0.arena.next_id);
    assert(xs[i+1].0.arena.nodes@.contains_key(k));
    assert(!xs[i].0.arena.nodes@.contains_key(k));
    assert forall|j: int| 0 <= j <= edits.len() implies
        (#[trigger] xs[j].0.arena.nodes@.contains_key(k) == (i < j)) by {
        if j <= i {
            interval_ids::<H>(xs, edits, rx, j, i);
        } else {
            interval_ids::<H>(xs, edits, rx, i+1, j);
        }
    }
    i
}
}

verus! {
spec fn issues(es: Seq<Edit>, j: int, offset: int) -> bool {
    budget(es, j) <= offset < budget(es, j) + crate::wrapping::cost(es[j])
}

proof fn unique_edit(es: Seq<Edit>, offset: int) -> (j: int)
    requires 0 <= offset < budget(es, es.len() as int),
    ensures 0 <= j < es.len(), issues(es, j, offset), only_wrap(es[j]),
        forall|t: int| 0 <= t < es.len() ==> (#[trigger] issues(es, t, offset) == (t == j)),
{
    let j = crate::mixed::allocation_index(es, es.len() as int, offset);
    assert(budget(es, j+1) == budget(es, j) + crate::wrapping::cost(es[j]));
    assert forall|t: int| 0 <= t < es.len() implies
        (#[trigger] issues(es, t, offset) == (t == j)) by {
        if t < j {
            crate::wrapping::monotone(es, t+1, j);
            assert(budget(es, t+1) == budget(es, t) + crate::wrapping::cost(es[t]));
        } else if j < t {
            crate::wrapping::monotone(es, j+1, t);
        }
    }
    j
}

// A new list and its first item belong to the same edit. Their offsets
// within that edit distinguish the two nodes.
proof fn issued_edit<H: EditHandler>(
    xs: Seq<State>, edits: Batches, rx: Seq<Outcome<H::Error>>, start: int, n: int, k: u64,
) -> (origin: (int, int))
    requires code_run::<H>(xs, edits, rx), 0 <= start <= n <= edits.len(),
        !xs[start].0.arena.nodes@.contains_key(k), xs[n].0.arena.nodes@.contains_key(k),
    ensures ({
        let (i, j) = origin;
        let es = edits[i]@;
        let base = xs[i].0.arena.next_id;
        &&& start <= i < n && rx[i].is_ok()
        &&& forall|b: int| 0 <= b <= edits.len() ==>
            (#[trigger] xs[b].0.arena.nodes@.contains_key(k) == (i < b))
        &&& 0 <= j < es.len() && only_wrap(es[j])
        &&& issues(es, j, k - base)
        &&& forall|t: int| 0 <= t < es.len() ==> (#[trigger] issues(es, t, k - base) == (t == j))
        &&& crate::mixed::created(xs[n].0, es[j], base + budget(es, j))
    }),
{
    hide(code_run);
    hide(succeeds);
    hide(predicted_ids);
    hide(crate::mixed::created);
    hide(issues);
    let i = issued_by::<H>(xs, edits, rx, start, n, k);
    let es = edits[i]@;
    run_summary::<H>(xs, edits, rx, i);
    run_summary::<H>(xs, edits, rx, i+1);
    prediction_step(xs[0].0, edits, i);
    let base = xs[i].0.arena.next_id;
    assert(succeeds(xs[0].0, edits, i));
    assert(xs[i+1].0.arena.next_id == base + budget(es, es.len() as int));
    let j = unique_edit(es, k - base);
    run_wrapper::<H>(xs, edits, rx, n, i, j);
    (i, j)
}
}

verus! {
// Index records by position: separate edits can emit identical changes.
proof fn record_batch<X>(rx: Seq<Outcome<X>>, n: int, r: int) -> (i: int)
    requires 0 <= n <= rx.len(), 0 <= r < combined(rx, n).len(),
    ensures 0 <= i < n, rx[i].is_ok(),
        combined(rx, i).len() <= r < combined(rx, i+1).len(),
        combined(rx, n)[r] == records(rx[i])[r - combined(rx, i).len()],
        forall|b: int| 0 <= b <= n ==> ((#[trigger] combined(rx, b)).len() <= r) == (b <= i),
    decreases n,
{
    let prior = combined(rx, n-1);
    if r < prior.len() {
        let i = record_batch(rx, n-1, r);
        assert(combined(rx, n)[r] == prior[r]);
        i
    } else {
        assert(records(rx[n-1]).len() > 0);
        assert forall|b: int| 0 <= b <= n implies
            ((#[trigger] combined(rx, b)).len() <= r) == (b <= n-1) by {
            if b < n { combined_growth(rx, b, n-1); }
        }
        n-1
    }
}

proof fn combined_growth<X>(rx: Seq<Outcome<X>>, a: int, b: int)
    requires 0 <= a <= b <= rx.len(),
    ensures combined(rx, a).len() <= combined(rx, b).len(),
    decreases b-a,
{
    if a < b { combined_growth(rx, a, b-1); }
}

spec fn emitted(v: crate::mixed::Texts, e: Edit) -> Log {
    match e {
        Edit::ReplaceNodeText { node, text } => crate::replacement::log(node, v[node], text@),
        _ => crate::mixed::code_delta(e),
    }
}

proof fn edit_log_growth(v: crate::mixed::Texts, es: Seq<Edit>, a: int, b: int)
    requires 0 <= a <= b <= es.len(),
    ensures crate::mixed::code_history(v, es, a).1.len() <= crate::mixed::code_history(v, es, b).1.len(),
    decreases b-a,
{
    if a < b { edit_log_growth(v, es, a, b-1); }
}

proof fn record_edit(v: crate::mixed::Texts, es: Seq<Edit>, n: int, r: int) -> (j: int)
    requires 0 <= n <= es.len(), 0 <= r < crate::mixed::code_history(v, es, n).1.len(),
    ensures 0 <= j < n,
        forall|t: int| 0 <= t <= n ==>
            ((#[trigger] crate::mixed::code_history(v, es, t)).1.len() <= r) == (t <= j),
        ({
            let prior = crate::mixed::code_history(v, es, j);
            let delta = emitted(prior.0, es[j]);
            &&& 0 <= r - prior.1.len() < delta.len()
            &&& crate::mixed::code_history(v, es, n).1[r] == delta[r - prior.1.len()]
        }),
    decreases n,
{
    let prior = crate::mixed::code_history(v, es, n-1);
    let log = crate::mixed::code_history(v, es, n).1;
    assert(log == prior.1 + emitted(prior.0, es[n-1]));
    if r < prior.1.len() {
        let j = record_edit(v, es, n-1, r);
        assert(log[r] == prior.1[r]);
        j
    } else {
        assert forall|t: int| 0 <= t <= n implies
            ((#[trigger] crate::mixed::code_history(v, es, t)).1.len() <= r) == (t <= n-1) by {
            if t < n { edit_log_growth(v, es, t, n-1); }
        }
        n-1
    }
}

#[verifier::spinoff_prover]
proof fn record_origin<H: EditHandler>(
    xs: Seq<State>, edits: Batches, rx: Seq<Outcome<H::Error>>, n: int, r: int,
) -> (origin: (int, int))
    requires code_run::<H>(xs, edits, rx), 0 <= n <= edits.len(), 0 <= r < combined(rx, n).len(),
    ensures ({
        let (i, j) = origin;
        let es = edits[i]@;
        let v = predicted_history(xs[0].0, edits, i).0;
        let local = r - combined(rx, i).len();
        let prior = crate::mixed::code_history(v, es, j);
        let delta = emitted(prior.0, es[j]);
        &&& 0 <= i < n && rx[i].is_ok() && 0 <= j < es.len()
        &&& forall|b: int| 0 <= b <= n ==> ((#[trigger] combined(rx, b)).len() <= r) == (b <= i)
        &&& forall|t: int| 0 <= t <= es.len() ==>
            ((#[trigger] crate::mixed::code_history(v, es, t)).1.len() <= local) == (t <= j)
        &&& 0 <= local - prior.1.len() < delta.len()
        &&& combined(rx, n)[r] == delta[local - prior.1.len()]
    }),
{
    hide(succeeds);
    hide(crate::mixed::code_history);
    hide(emitted);
    let i = record_batch(rx, n, r);
    run_summary::<H>(xs, edits, rx, n);
    run_history::<H>(xs, edits, rx, i);
    run_history::<H>(xs, edits, rx, i+1);
    let prior = predicted_history(xs[0].0, edits, i);
    let es = edits[i]@;
    let log = crate::mixed::code_history(prior.0, es, es.len() as int).1;
    assert(succeeds(xs[0].0, edits, i));
    assert(prior.1 + records(rx[i]) == prior.1 + log);
    compare_tail(prior.1, records(rx[i]), log);
    let j = record_edit(prior.0, es, es.len() as int, r - prior.1.len());
    (i, j)
}
}

verus! {
// Read the actual outcome at any boundary, including the fast path for
// single replacements and rollback after a failed staged operation.
#[verifier::spinoff_prover]
proof fn replay_transaction<H: EditHandler>(
    xs: Seq<State>, edits: Batches, rx: Seq<Outcome<H::Error>>, i: int,
)
    requires code_run::<H>(xs, edits, rx), 0 <= i < edits.len(),
    ensures
        rx[i].is_ok() ==> crate::replacement::committed(
            xs[i].0, xs[i+1].0, edits[i]@, records(rx[i])),
        rx[i].is_err() ==> xs[i+1] == xs[i] && records(rx[i]) == seq![],
{
    hide(planned);
    hide(code_batch);
    hide(crate::mixed::code_result);
    hide(crate::mixed::code_history);
    hide(predicted);
    predict_sequence::<H>(xs, edits, rx, i);
    predict_call(xs[i].0, predicted(xs[0].0, edits, i), edits[i]@);
    assert(invoke::<H>.ensures((xs[i], edits[i]), (xs[i+1], rx[i])));
}
}

verus! {
// Carry only the reconstructed texts and record count between calls.
// An error has no committed log and leaves both components untouched.
spec fn replay_run<X>(
    initial: Document, edits: Batches, rx: Seq<Outcome<X>>, n: int,
) -> (crate::mixed::Texts, int)
    decreases n,
{
    if n <= 0 { (crate::replacement::initial_texts(initial), 0int) } else {
        let prior = replay_run(initial, edits, rx, n-1);
        if rx[n-1].is_ok() {
            let es = edits[n-1]@;
            let next = crate::replacement::read_blocks(prior.0, es, records(rx[n-1]), es.len() as int);
            (next.0, prior.1 + next.1)
        } else { prior }
    }
}

proof fn replay_sequence<H: EditHandler>(
    xs: Seq<State>, edits: Batches, rx: Seq<Outcome<H::Error>>, n: int,
)
    requires code_run::<H>(xs, edits, rx), 0 <= n <= edits.len(),
    ensures replay_run(xs[0].0, edits, rx, n)
        == (crate::replacement::initial_texts(xs[n].0), combined(rx, n).len() as int),
    decreases n,
{
    hide(code_batch);
    hide(crate::mixed::code_result);
    hide(crate::mixed::exact_result);
    hide(planned);
    hide(predicted);
    hide(budget);
    if n > 0 {
        let i = n-1;
        replay_sequence::<H>(xs, edits, rx, i);
        replay_transaction::<H>(xs, edits, rx, i);
        if rx[i].is_ok() {
            predict_sequence::<H>(xs, edits, rx, i);
            predict_call(xs[i].0, predicted(xs[0].0, edits, i), edits[i]@);
            assert(invoke::<H>.ensures((xs[i], edits[i]), (xs[n], rx[i])));
            crate::replacement::committed_texts(xs[i].0, xs[n].0, edits[i]@, records(rx[i]));
        }
    }
}
}

verus! {
// Only the requested edits are grouped into transactions. Neither the
// acceptance flags nor the record boundaries are inputs to this reader.
spec fn replay_stream(doc: Document, edits: Batches, stream: Log, n: int) -> (crate::mixed::Texts, int)
    decreases n,
{
    if n <= 0 { (crate::replacement::initial_texts(doc), 0int) } else {
        let i = n-1;
        let (texts, pos) = replay_stream(doc, edits, stream, i);
        if succeeds(doc, edits, i) {
            let es = edits[i]@;
            let next = crate::replacement::read_blocks(texts, es, stream.skip(pos), es.len() as int);
            (next.0, pos + next.1)
        } else { (texts, pos) }
    }
}

proof fn stream_prefix<X>(rx: Seq<Outcome<X>>, i: int, n: int)
    requires 0 <= i <= n <= rx.len(),
    ensures combined(rx, i).len() <= combined(rx, n).len(),
        combined(rx, n).take(combined(rx, i).len() as int) == combined(rx, i),
    decreases n-i,
{
    if i < n {
        stream_prefix(rx, i, n-1);
        let len = combined(rx, i).len() as int;
        assert(combined(rx, n).take(len) =~= combined(rx, n-1).take(len));
    } else {
        assert(combined(rx, n).take(combined(rx, n).len() as int) =~= combined(rx, n));
    }
}

proof fn remaining_stream<X>(rx: Seq<Outcome<X>>, j: int, n: int)
    requires 0 <= j < n <= rx.len(),
    ensures combined(rx, n).skip(combined(rx, j).len() as int) ==
        records(rx[j]) + combined(rx, n).skip(combined(rx, j+1).len() as int),
{
    let stream = combined(rx, n);
    let tail = stream.skip(combined(rx, j+1).len() as int);
    stream_prefix(rx, j+1, n);
    assert(stream =~= (combined(rx, j) + records(rx[j])) + tail);
    assert(stream.skip(combined(rx, j).len() as int) =~= records(rx[j]) + tail);
}

proof fn replay_stream_prefix<H: EditHandler>(
    xs: Seq<State>, edits: Batches, rx: Seq<Outcome<H::Error>>, i: int, n: int,
)
    requires code_run::<H>(xs, edits, rx), 0 <= i <= n <= edits.len(),
    ensures replay_stream(xs[0].0, edits, combined(rx, n), i) == replay_run(xs[0].0, edits, rx, i),
    decreases i,
{
    hide(code_run);
    hide(carries);
    hide(crate::mixed::allocated);
    hide(crate::mixed::preserves_kinds);
    hide(predicted_order);
    hide(predicted_parents);
    hide(succeeds);
    hide(planned);
    hide(predicted);
    assert(rx.len() == edits.len()) by { reveal(code_run); }
    if i > 0 {
        let j = i-1;
        let doc = xs[0].0;
        let stream = combined(rx, n);
        replay_stream_prefix::<H>(xs, edits, rx, j, n);
        run_summary::<H>(xs, edits, rx, i);
        assert(rx[j].is_ok() == succeeds(doc, edits, j));
        if rx[j].is_ok() {
            replay_sequence::<H>(xs, edits, rx, j);
            replay_sequence::<H>(xs, edits, rx, i);
            let (texts, pos) = replay_run(doc, edits, rx, j);
            let es = edits[j]@;
            let cs = records(rx[j]);
            let tail = stream.skip(combined(rx, i).len() as int);
            remaining_stream(rx, j, n);
            assert(stream.skip(pos) == cs + tail);
            assert(crate::replacement::read_blocks(texts, es, cs, es.len() as int).1 == cs.len());
            crate::replacement::read_with_tail(texts, es, cs, tail, es.len() as int);
        }
    }
}

proof fn replay_stream_state<H: EditHandler>(
    xs: Seq<State>, edits: Batches, rx: Seq<Outcome<H::Error>>, i: int, n: int,
)
    requires code_run::<H>(xs, edits, rx), 0 <= i <= n <= edits.len(),
    ensures ({
        let stream = combined(rx, n);
        let (texts, pos) = replay_stream(xs[0].0, edits, stream, i);
        &&& texts == crate::replacement::initial_texts(xs[i].0)
        &&& 0 <= pos <= stream.len()
        &&& stream.take(pos) == combined(rx, i)
        &&& i == n ==> pos == stream.len()
        &&& carries(xs[0], xs[i], stream.take(pos))
        &&& forall|j: int| 0 <= j < i ==> (#[trigger] rx[j]).is_ok() == succeeds(xs[0].0, edits, j)
    }),
{
    hide(succeeds);
    hide(carries);
    replay_sequence::<H>(xs, edits, rx, i);
    replay_stream_prefix::<H>(xs, edits, rx, i, n);
    stream_prefix(rx, i, n);
    run_summary::<H>(xs, edits, rx, i);
}
}

verus! {
// Only the initial state and requested batches determine the expected
// observations. The state at the boundary is the object being checked.
spec fn predicted_state(initial: State, edits: Batches, n: int, actual: State) -> bool {
    let doc = initial.0;
    let a = actual.0;
    let cs = predicted_history(doc, edits, n).1;
    &&& ready(actual)
    &&& carries(initial, actual, cs)
    &&& order_matches(doc, cs)
    &&& crate::order::order(a) == predicted_order(doc, edits, n)
    &&& crate::mixed::parents(a) == predicted_parents(doc, edits, n)
    &&& crate::mixed::allocated(doc, a)
    &&& a.arena.next_id == doc.arena.next_id + predicted_ids(doc, edits, n)
    &&& crate::mixed::preserves_kinds(doc, a)
    &&& replay_stream(doc, edits, cs, n) == (crate::replacement::initial_texts(a), cs.len() as int)
    &&& forall|i: int, j: int| 0 <= i < n && succeeds(doc, edits, i) && 0 <= j < edits[i]@.len()
        ==> crate::mixed::created(a, #[trigger] edits[i]@[j],
            doc.arena.next_id + predicted_ids(doc, edits, i) + budget(edits[i]@, j))
    &&& forall|p: TextBlockPosition| #[trigger] in_bounds(doc, p) ==>
        end(cs, p).offset == scalar_offset(cs, p, cs.len() as int)
}

spec fn predicted_outcome<X>(initial: Document, edits: Batches, i: int, result: Outcome<X>) -> bool {
    let prior = predicted_history(initial, edits, i).1;
    let next = predicted_history(initial, edits, i+1).1;
    &&& result.is_ok() == succeeds(initial, edits, i)
    &&& records(result) == next.skip(prior.len() as int)
}

#[verifier::spinoff_prover]
proof fn prediction_boundary<H: EditHandler>(
    xs: Seq<State>, edits: Batches, rx: Seq<Outcome<H::Error>>, n: int,
)
    requires code_run::<H>(xs, edits, rx), 0 <= n <= edits.len(),
    ensures predicted_state(xs[0], edits, n, xs[n]),
        predicted_history(xs[0].0, edits, n).1 == combined(rx, n),
{
    hide(code_run);
    hide(ready);
    hide(succeeds);
    hide(predicted_history);
    hide(predicted_order);
    hide(predicted_parents);
    hide(predicted_ids);
    hide(replay_stream);
    hide(order_matches);
    hide(crate::mixed::created);
    hide(crate::mixed::allocated);
    hide(crate::mixed::preserves_kinds);
    hide(crate::order::order);
    hide(crate::mixed::parents);
    hide(budget);
    run_summary::<H>(xs, edits, rx, n);
    code_cursors::<H>(xs, edits, rx, n);
    replay_stream_state::<H>(xs, edits, rx, n, n);
    let doc = xs[0].0;
    assert forall|i: int, j: int| 0 <= i < n && succeeds(doc, edits, i) && 0 <= j < edits[i]@.len()
        implies crate::mixed::created(xs[n].0, #[trigger] edits[i]@[j],
            doc.arena.next_id + predicted_ids(doc, edits, i) + budget(edits[i]@, j)) by {
        run_wrapper::<H>(xs, edits, rx, n, i, j);
    }
}

#[verifier::spinoff_prover]
proof fn prediction_run<H: EditHandler>(
    xs: Seq<State>, edits: Batches, rx: Seq<Outcome<H::Error>>,
)
    requires code_run::<H>(xs, edits, rx),
    ensures
        forall|n: int| 0 <= n <= edits.len() ==>
            predicted_state(xs[0], edits, n, #[trigger] xs[n])
            && predicted_history(xs[0].0, edits, n).1 == combined(rx, n),
        forall|i: int| 0 <= i < edits.len() ==>
            predicted_outcome(xs[0].0, edits, i, #[trigger] rx[i])
            && (!succeeds(xs[0].0, edits, i) ==> xs[i+1] == xs[i]),
{
    hide(code_run);
    hide(predicted_state);
    hide(predicted_history);
    hide(succeeds);
    assert(xs.len() == edits.len()+1 && rx.len() == edits.len()) by { reveal(code_run); }
    assert forall|n: int| 0 <= n <= edits.len() implies
        predicted_state(xs[0], edits, n, #[trigger] xs[n])
        && predicted_history(xs[0].0, edits, n).1 == combined(rx, n) by {
        prediction_boundary::<H>(xs, edits, rx, n);
    }
    assert forall|i: int| 0 <= i < edits.len() implies
        predicted_outcome(xs[0].0, edits, i, #[trigger] rx[i])
        && (!succeeds(xs[0].0, edits, i) ==> xs[i+1] == xs[i]) by {
        run_summary::<H>(xs, edits, rx, i+1);
        replay_transaction::<H>(xs, edits, rx, i);
        prediction_boundary::<H>(xs, edits, rx, i);
        prediction_boundary::<H>(xs, edits, rx, i+1);
        assert(combined(rx, i+1).skip(combined(rx, i).len() as int) =~= records(rx[i]));
    }
}
}

use vstd::std_specs::iter::IteratorSpec;

verus! {
spec fn plan(initial: State, edits: Batches) -> bool {
    &&& ready(initial)
    &&& forall|i: int| 0 <= i < edits.len() ==> {
        let es = #[trigger] edits[i]@;
        let doc = initial.0;
        &&& planned(predicted(doc, edits, i), es)
        &&& doc.arena.next_id + predicted_ids(doc, edits, i) + budget(es, es.len() as int) <= u64::MAX
    }
}

#[verifier::prophetic]
spec fn invoked<H: EditHandler>(xs: Seq<State>, edits: Batches, rx: Seq<Outcome<H::Error>>) -> bool {
    &&& xs.len() == rx.len()+1 && rx.len() <= edits.len()
    &&& forall|i: int| 0 <= i < rx.len() ==>
        invoke::<H>.ensures((xs[i], edits[i]), (xs[i+1], #[trigger] rx[i]))
}

#[verifier::spinoff_prover]
proof fn next_planned_call<H: EditHandler>(xs: Seq<State>, edits: Batches, rx: Seq<Outcome<H::Error>>)
    requires invoked::<H>(xs, edits, rx), plan(xs[0], edits), rx.len() < edits.len(),
    ensures invoke::<H>.requires((xs.last(), edits[rx.len() as int])),
{
    hide(planned);
    hide(predicted);
    hide(code_batch);
    hide(budget);
    hide(predicted_ids);
    let i = rx.len() as int;
    predict_sequence::<H>(xs, edits, rx, i);
    predict_call(xs[i].0, predicted(xs[0].0, edits, i), edits[i]@);
}

proof fn extend_calls<H: EditHandler>(
    xs: Seq<State>, edits: Batches, rx: Seq<Outcome<H::Error>>, next: State, result: Outcome<H::Error>,
)
    requires invoked::<H>(xs, edits, rx), rx.len() < edits.len(),
        invoke::<H>.ensures((xs.last(), edits[rx.len() as int]), (next, result)),
    ensures invoked::<H>(xs.push(next), edits, rx.push(result)),
{
    assert forall|i: int| 0 <= i < rx.len()+1 implies
        invoke::<H>.ensures((xs.push(next)[i], edits[i]),
            (xs.push(next)[i+1], #[trigger] rx.push(result)[i])) by {
        if i < rx.len() {
            assert(invoke::<H>.ensures((xs[i], edits[i]), (xs[i+1], rx[i])));
        }
    }
}

spec fn insertion_plan(initial: State, edits: Batches) -> bool {
    &&& ready(initial)
    &&& forall|i: int| 0 <= i < edits.len() ==>
        direct_inputs(initial.0, texts(initial.0, edits, i), #[trigger] edits[i]@)
}

spec fn insertion_state(initial: State, edits: Batches, actual: State) -> bool {
    let n = edits.len() as int;
    &&& plain::frame(initial.0, actual.0)
    &&& actual.0.arena.next_id == initial.0.arena.next_id
    &&& reflects(initial.0, actual.0, texts(initial.0, edits, n))
    &&& carries(initial, actual, predicted_log(initial.0, edits, n))
    &&& forall|p: TextBlockPosition| #[trigger] in_bounds(initial.0, p) ==> {
        let q = end(predicted_log(initial.0, edits, n), p);
        &&& in_bounds(actual.0, q) && q.block == p.block && q.affinity == p.affinity
        &&& q.offset == predicted_offset(initial.0, p, edits, n)
    }
}

proof fn insertion_next<H: EditHandler>(xs: Seq<State>, edits: Batches, rx: Seq<Outcome<H::Error>>)
    requires invoked::<H>(xs, edits, rx), insertion_plan(xs[0], edits), rx.len() < edits.len(),
    ensures invoke::<H>.requires((xs.last(), edits[rx.len() as int])),
{
    hide(direct_inputs);
    hide(texts);
    hide(budget);
    hide(plain::batch);
    let i = rx.len() as int;
    plain_sequence::<H>(xs, edits, rx, i);
    plain_call(xs[0].0, xs[i].0, texts(xs[0].0, edits, i), edits[i]@);
}

proof fn insertion_finish<H: EditHandler>(xs: Seq<State>, edits: Batches, rx: Seq<Outcome<H::Error>>)
    requires invoked::<H>(xs, edits, rx), insertion_plan(xs[0], edits), rx.len() == edits.len(),
    ensures insertion_state(xs[0], edits, xs.last()),
{
    hide(direct_inputs);
    hide(texts);
    hide(predicted_log);
    hide(predicted_offset);
    let n = edits.len() as int;
    plain_sequence::<H>(xs, edits, rx, n);
    assert forall|p: TextBlockPosition| #[trigger] in_bounds(xs[0].0, p) implies {
        let q = end(predicted_log(xs[0].0, edits, n), p);
        &&& in_bounds(xs.last().0, q) && q.block == p.block && q.affinity == p.affinity
        &&& q.offset == predicted_offset(xs[0].0, p, edits, n)
    } by {
        cursor_sequence::<H>(xs, edits, rx, n, p);
    }
}

pub(crate) open spec fn resolved_span(s: State, anchor: crate::NodePosition, focus: crate::NodePosition) -> bool {
    &&& crate::resolve_scan::correct(s.0, s.1.anchor, crate::resolve::point(anchor))
    &&& crate::resolve_scan::correct(s.0, s.1.focus, crate::resolve::point(focus))
}

spec fn resolvable(s: State) -> bool {
    &&& ready(s)
    &&& exists|a: crate::NodePosition, f: crate::NodePosition| #[trigger] resolved_span(s, a, f)
}

// The executable witnesses come from both directions of the production
// position conversion, including when the selection is a caret.
fn resolve_span(s: &State)
    requires ready(*s),
    ensures resolvable(*s),
{
    let anchor = crate::resolve_pair::valid(&s.0, s.1.anchor);
    let focus = crate::resolve_pair::valid(&s.0, s.1.focus);
    assert(resolved_span(*s, anchor, focus));
}

#[verifier::prophetic]
spec fn checked_prefix<H: EditHandler>(xs: Seq<State>, edits: Batches) -> bool {
    &&& forall|i: int| 0 <= i < xs.len() ==> resolvable(#[trigger] xs[i])
    &&& forall|i: int| 0 <= i < xs.len()-1 ==> supported::<H>(xs[i].0, #[trigger] edits[i]@)
}

proof fn extend_resolution<H: EditHandler>(xs: Seq<State>, edits: Batches, next: State)
    requires checked_prefix::<H>(xs, edits), 0 < xs.len() <= edits.len(),
        invoke::<H>.requires((xs.last(), edits[xs.len()-1])), resolvable(next),
    ensures checked_prefix::<H>(xs.push(next), edits),
{
    hide(resolvable);
    hide(supported);
    let ys = xs.push(next);
    assert forall|i: int| 0 <= i < ys.len() implies resolvable(#[trigger] ys[i]) by {
        if i < xs.len() { assert(ys[i] == xs[i]); }
    }
    assert forall|i: int| 0 <= i < ys.len()-1 implies
        supported::<H>(ys[i].0, #[trigger] edits[i]@) by {
        assert(ys[i] == xs[i]);
        if i == xs.len()-1 { assert(xs[i] == xs.last()); }
    }
}

#[verifier::prophetic]
spec fn resolved_run<H: EditHandler>(
    initial: State, edits: Batches, out: State, xs: Seq<State>, rx: Seq<Outcome<H::Error>>,
) -> bool {
    &&& invoked::<H>(xs, edits, rx)
    &&& xs[0] == initial && xs.last() == out && rx.len() == edits.len()
    &&& checked_prefix::<H>(xs, edits)
    &&& forall|i: int| 0 <= i <= edits.len() ==> carries(initial, #[trigger] xs[i], combined(rx, i))
    &&& forall|i: int| 0 <= i < edits.len() && (#[trigger] rx[i]).is_err() ==> xs[i+1] == xs[i]
}

proof fn resolved_history<H: EditHandler>(
    initial: State, edits: Batches, out: State, xs: Seq<State>, rx: Seq<Outcome<H::Error>>,
)
    requires invoked::<H>(xs, edits, rx), checked_prefix::<H>(xs, edits),
        ready(initial), xs[0] == initial, xs.last() == out, rx.len() == edits.len(),
    ensures resolved_run::<H>(initial, edits, out, xs, rx),
{
    hide(carries);
    hide(supported);
    assert forall|i: int| 0 <= i <= edits.len() implies
        carries(initial, #[trigger] xs[i], combined(rx, i)) by {
        transactions::<H>(xs, edits, rx, i);
    }
    transactions::<H>(xs, edits, rx, edits.len() as int);
}

// Executable verification harness. Only the current state is retained at
// runtime. The call history exists only in proofs.
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
fn execute_plan<H: EditHandler>(initial: State, edits: Vec<Vec<Edit>>) -> (out: State)
    requires plan(initial, edits@) || insertion_plan(initial, edits@),
    ensures insertion_plan(initial, edits@) ==> insertion_state(initial, edits@, out),
        plan(initial, edits@) ==> predicted_state(initial, edits@, edits.len() as int, out),
        resolvable(out),
        exists|xs: Seq<State>, rx: Seq<Outcome<H::Error>>|
            #[trigger] resolved_run::<H>(initial, edits@, out, xs, rx),
{
    hide(resolved_run);
    hide(resolvable);
    hide(supported);
    hide(ready);
    hide(predicted_state);
    hide(insertion_state);
    hide(planned);
    hide(direct_inputs);
    resolve_span(&initial);
    let mut state = initial;
    let mut iter = edits.into_iter();
    let ghost mut xs = seq![initial];
    let ghost mut rx = Seq::<Outcome<H::Error>>::empty();
    loop
        invariant
            plan(initial, edits@) || insertion_plan(initial, edits@), invoked::<H>(xs, edits@, rx),
            xs[0] == initial, xs.last() == state, checked_prefix::<H>(xs, edits@),
            iter.obeys_prophetic_iter_laws(),
            iter.remaining() == edits@.skip(rx.len() as int),
        decreases edits@.len() - rx.len(),
    {
        let Some(batch) = iter.next() else {
            proof {
                assert(rx.len() == edits@.len());
                resolved_history::<H>(initial, edits@, state, xs, rx);
                assert(resolvable(xs[xs.len()-1]));
                if plan(initial, edits@) {
                    assert(code_run::<H>(xs, edits@, rx));
                    prediction_run::<H>(xs, edits@, rx);
                    assert(predicted_state(initial, edits@, edits@.len() as int, xs[edits@.len() as int]));
                }
                if insertion_plan(initial, edits@) {
                    insertion_finish::<H>(xs, edits@, rx);
                }
            }
            return state;
        };
        proof {
            assert(batch == edits@[rx.len() as int]);
            if plan(initial, edits@) {
                next_planned_call::<H>(xs, edits@, rx);
            } else {
                insertion_next::<H>(xs, edits@, rx);
            }
        }
        let (next, result) = invoke::<H>(state, batch);
        resolve_span(&next);
        proof {
            extend_resolution::<H>(xs, edits@, next);
            extend_calls::<H>(xs, edits@, rx, next, result);
            assert(iter.remaining() =~= edits@.skip(rx.len() as int + 1));
            xs = xs.push(next);
            rx = rx.push(result);
        }
        state = next;
    }
}
}

verus! {
pub(crate) proof fn direct_agreement(doc: Document, a: Document, b: Document, es: Seq<Edit>, x: Log, y: Log)
    requires sound(a), sound(b), code_batch(doc, es),
        crate::mixed::code_result(doc, a, es), crate::mixed::code_result(doc, b, es),
        crate::mixed::exact_result(doc, a, es, x), crate::mixed::exact_result(doc, b, es, y),
        crate::mixed::wraps(es) ==> x.len() == 0 && y.len() == 0,
        a.arena.next_id == b.arena.next_id,
        a.arena.next_id == doc.arena.next_id + budget(es, es.len() as int),
    ensures same_document(a, b), x == y,
{
    hide(crate::order::batch);
    hide(crate::mixed::parent_batch);
    hide(crate::order::order);
    hide(crate::mixed::parents);
    hide(crate::mixed::code_history);
    compare_shape(a, b);
    let v = IMap::new(|id: NodeId| code_node(doc, id), |id: NodeId| crate::plain::content(doc, id));
    assert(crate::mixed::seed(doc, es, v));
    if exists|id: NodeId| code_node(doc, id) {
        let witness = choose|id: NodeId| code_node(doc, id);
        assert(crate::mixed::tracked(doc, witness, v));
    } else {
        assert forall|j: int| 0 <= j < es.len() implies only_wrap(#[trigger] es[j]) by {
            if let Some((at, _)) = insertion(es[j]) {
                assert(!code_node(doc, at.block));
            } else {
                match es[j] {
                    Edit::ReplaceNodeText { node, .. } => { assert(!code_node(doc, node)); },
                    Edit::Delete(span) => { assert(!code_node(doc, span.anchor.block)); },
                    _ => {},
                }
            }
        }
        assert(crate::mixed::wraps(es));
        assert(x =~= y);
    }
    assert(x == y);
    assert forall|k: u64| #[trigger] a.arena.nodes@.contains_key(k) implies same_value(a, b, k) by {
        if !doc.arena.nodes@.contains_key(k) {
            let base = doc.arena.next_id as int;
            let j = crate::mixed::allocation_index(es, es.len() as int, k - base);
            compare_fresh(a, b, k, es, j, base);
        } else {
            if code_node(doc, NodeId(k)) {
                assert(crate::mixed::tracked(doc, NodeId(k), v));
                assert(crate::plain::content(a, NodeId(k)) == crate::plain::content(b, NodeId(k)));
            }
            compare_original(doc, a, b, k);
        }
    }
}

fn direct_preview<H: EditHandler>(
    doc: Document, preview: crate::dispatch::Transaction<H>, apply: crate::dispatch::Transaction<H>,
)
    requires sound(doc), single_replace(preview.edits@), code_batch(doc, preview.edits@),
        preview.edits@ == apply.edits@,
{
    let ghost es = preview.edits@;
    proof {
        reveal_with_fuel(budget, 2);
        assert(budget(es, es.len() as int) == 0);
    }
    let staged = preview.stage(&doc);
    let mut actual = doc;
    let committed = apply.apply(&mut actual, None);
    proof {
        assert(staged.is_ok() && committed.is_ok());
        direct_agreement(doc, staged.unwrap().0, actual, es,
            staged.unwrap().1.records(), committed.unwrap().records());
    }
}

spec fn equal_payload(a: Document, b: Document, k: u64) -> bool {
    match (a.arena.nodes@[k].kind, b.arena.nodes@[k].kind) {
        (crate::NodeKind::Text(x), crate::NodeKind::Text(y)) => x.0@ == y.0@,
        (crate::NodeKind::Code(x), crate::NodeKind::Code(y)) => x.0@ == y.0@,
        _ => same_value(a, b, k),
    }
}

proof fn direct_plain_agreement(doc: Document, a: Document, b: Document, values: Contents)
    requires plain::frame(doc, a), plain::frame(doc, b),
        reflects(doc, a, values), reflects(doc, b, values),
    ensures crate::mixed::same_shape(a, b),
        forall|k: u64| #[trigger] a.arena.nodes@.contains_key(k) ==> equal_payload(a, b, k),
{
    assert(crate::mixed::same_shape(a, doc)) by {
        assert forall|k: u64| #[trigger] a.arena.nodes@.contains_key(k) implies
            doc.arena.nodes@.contains_key(k) by {}
    }
    crate::mixed::compose_shape(a, doc, b);
    assert forall|k: u64| #[trigger] a.arena.nodes@.contains_key(k) implies equal_payload(a, b, k) by {
        assert(doc.arena.nodes@.contains_key(k));
        if exists|id: NodeId| plain::plain(doc, id) && #[trigger] plain::leaf(doc, id).0 == k {
            let id = choose|id: NodeId| plain::plain(doc, id) && #[trigger] plain::leaf(doc, id).0 == k;
            assert(plain::metadata(doc, a, id));
            assert(plain::metadata(doc, b, id));
            assert(plain::content(a, id) == plain::content(b, id));
        }
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn direct_runs<H: EditHandler, G: EditHandler>(
    xs: Seq<State>, ys: Seq<State>, edits: Batches,
    rx: Seq<Outcome<H::Error>>, ry: Seq<Outcome<G::Error>>, n: int,
)
    requires
        xs.len() == edits.len()+1, ys.len() == xs.len(),
        rx.len() == edits.len(), ry.len() == edits.len(),
        0 <= n <= edits.len(), ready(xs[0]), ready(ys[0]), xs[0].0 == ys[0].0,
        forall|i: int| 0 <= i < edits.len() ==>
            direct_inputs(xs[0].0, texts(xs[0].0, edits, i), #[trigger] edits[i]@),
        forall|i: int| 0 <= i < edits.len() ==>
            invoke::<H>.ensures((xs[i], edits[i]), (xs[i+1], #[trigger] rx[i])),
        forall|i: int| 0 <= i < edits.len() ==>
            invoke::<G>.ensures((ys[i], edits[i]), (ys[i+1], #[trigger] ry[i])),
    ensures
        combined(rx, n) == combined(ry, n),
        carries(xs[0], xs[n], combined(rx, n)), carries(ys[0], ys[n], combined(rx, n)),
        xs[0].1 == ys[0].1 ==> xs[n].1 == ys[n].1,
        xs[n].0.arena.next_id == ys[n].0.arena.next_id,
        crate::mixed::same_shape(xs[n].0, ys[n].0),
        forall|k: u64| #[trigger] xs[n].0.arena.nodes@.contains_key(k) ==>
            equal_payload(xs[n].0, ys[n].0, k),
        forall|i: int| 0 <= i < n ==> (#[trigger] rx[i]).is_ok() == ry[i].is_ok()
            && records(rx[i]) == records(ry[i]),
{
    hide(direct_inputs);
    hide(accepts_text);
    hide(texts);
    hide(predicted_log);
    hide(plain::frame);
    hide(reflects);
    plain_sequence::<H>(xs, edits, rx, n);
    plain_sequence::<G>(ys, edits, ry, n);
    assert forall|i: int| 0 <= i < n implies (#[trigger] rx[i]).is_ok() == ry[i].is_ok()
        && records(rx[i]) == records(ry[i]) by {
        plain_sequence::<H>(xs, edits, rx, i);
        plain_sequence::<G>(ys, edits, ry, i);
        plain_sequence::<H>(xs, edits, rx, i+1);
        plain_sequence::<G>(ys, edits, ry, i+1);
        let prior = combined(rx, i);
        assert(prior + records(rx[i]) == prior + records(ry[i]));
        compare_tail(prior, records(rx[i]), records(ry[i]));
    }
    direct_plain_agreement(xs[0].0, xs[n].0, ys[n].0, texts(xs[0].0, edits, n));
}

proof fn direct_plain_batch(doc: Document, a: Document, b: Document, es: Seq<Edit>)
    requires plain::result(doc, a, es), plain::result(doc, b, es),
    ensures crate::mixed::same_shape(a, b),
        forall|k: u64| #[trigger] a.arena.nodes@.contains_key(k) ==> equal_payload(a, b, k),
{
    let values = IMap::new(|id: NodeId| plain::plain(doc, id),
        |id: NodeId| plain::expected(doc, id, es, es.len() as int));
    direct_plain_agreement(doc, a, b, values);
}

fn direct_batch_preview<H: EditHandler>(
    doc: Document, preview: crate::dispatch::Transaction<H>, apply: crate::dispatch::Transaction<H>,
    selection: Option<&mut BlockSpan>,
)
    requires sound(doc), code_batch(doc, preview.edits@) || plain::batch(doc, preview.edits@),
        preview.edits@ == apply.edits@,
        match selection {
            Some(span) => crate::validation::checkable(doc, *span),
            None => true,
        },
{
    let ghost es = preview.edits@;
    let ghost valid = match &selection {
        Some(span) => crate::validation::valid_span(doc, **span),
        None => true,
    };
    proof {
        if plain::batch(doc, es) {
            plain_conditions(doc, es, es.len() as int);
        }
    }
    let staged = preview.stage(&doc);
    let mut actual = doc;
    let committed = apply.apply(&mut actual, selection);
    proof {
        assert(committed.is_ok() == (staged.is_ok() && valid));
        if committed.is_ok() {
            let view = staged.unwrap().0;
            assert(staged.unwrap().1.records() == committed.unwrap().records()) by {
                if code_batch(doc, es) {
                    direct_agreement(doc, view, actual, es,
                        staged.unwrap().1.records(), committed.unwrap().records());
                }
            }
            if plain::batch(doc, es) {
                direct_plain_batch(doc, view, actual, es);
                assert(view.arena.next_id == doc.arena.next_id == actual.arena.next_id);
                assert forall|id: NodeId| #[trigger] plain::plain(doc, id) implies {
                    &&& plain::leaf(view, id) == plain::leaf(actual, id)
                    &&& plain::metadata(view, actual, id)
                    &&& plain::content(view, id) == plain::content(actual, id)
                } by {
                    assert(plain::retained(doc, view, id, es, es.len() as int));
                    assert(plain::retained(doc, actual, id, es, es.len() as int));
                }
            }
        } else {
            assert(actual == doc);
        }
    }
}
}

verus! {
spec fn equivalent_documents(a: State, b: State) -> bool {
    &&& a.0.arena.next_id == b.0.arena.next_id
    &&& crate::mixed::same_shape(a.0, b.0)
    &&& forall|k: u64| #[trigger] a.0.arena.nodes@.contains_key(k) ==> equal_payload(a.0, b.0, k)
}

spec fn runner_log(initial: State, edits: Batches) -> Log {
    let n = edits.len() as int;
    if insertion_plan(initial, edits) {
        predicted_log(initial.0, edits, n)
    } else {
        predicted_history(initial.0, edits, n).1
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
proof fn runner_code(initial: State, other: State, edits: Batches, n: int, x: State, y: State)
    requires initial.0 == other.0, plan(initial, edits), 0 <= n <= edits.len(),
        predicted_state(initial, edits, n, x), predicted_state(other, edits, n, y),
    ensures equivalent_documents(x, y),
{
    hide(predicted_history);
    hide(predicted_ids);
    hide(predicted_order);
    hide(predicted_parents);
    hide(replay_stream);
    hide(crate::order::order);
    hide(crate::mixed::parents);
    hide(succeeds);
    hide(planned);
    hide(budget);
    let doc = initial.0;
    let a = x.0;
    let b = y.0;
    compare_shape(a, b);
    assert forall|k: u64| #[trigger] a.arena.nodes@.contains_key(k) implies equal_payload(a, b, k) by {
        if doc.arena.nodes@.contains_key(k) {
            if code_node(doc, NodeId(k)) {
                crate::replacement::equal_code_text(a, b, NodeId(k));
            }
            compare_original(doc, a, b, k);
        } else {
            let i = allocation_batch(doc, edits, n, k - doc.arena.next_id);
            let es = edits[i]@;
            let base = doc.arena.next_id + predicted_ids(doc, edits, i);
            let j = crate::mixed::allocation_index(es, es.len() as int, k - base);
            compare_fresh(a, b, k, es, j, base);
        }
    }
}

fn runner_pair<H: EditHandler, G: EditHandler>(
    initial: State, other: State, first: Vec<Vec<Edit>>, second: Vec<Vec<Edit>>,
) -> (out: (State, State))
    requires initial.0 == other.0, ready(other), first@ == second@,
        plan(initial, first@) || insertion_plan(initial, first@),
    ensures equivalent_documents(out.0, out.1),
        runner_log(initial, first@) == runner_log(other, second@),
        carries(initial, out.0, runner_log(initial, first@)),
        carries(other, out.1, runner_log(initial, first@)),
        initial.1 == other.1 ==> out.0.1 == out.1.1,
        initial.1.anchor == other.1.focus ==> out.0.1.anchor == out.1.1.focus,
        initial.1.focus == other.1.anchor ==> out.0.1.focus == out.1.1.anchor,
{
    let a = execute_plan::<H>(initial, first);
    let b = execute_plan::<G>(other, second);
    proof {
        if insertion_plan(initial, first@) {
            direct_plain_agreement(initial.0, a.0, b.0, texts(initial.0, first@, first@.len() as int));
        } else {
            runner_code(initial, other, first@, first@.len() as int, a, b);
        }
    }
    (a, b)
}
}

verus! {
spec fn replacement_log(start: TextBlockPosition, end: TextBlockPosition, len: nat) -> Log {
    let block = start.block;
    let deleted = if start.offset < end.offset {
        seq![Change::Delete { block, start: start.offset, end: end.offset }]
    } else { seq![] };
    if len == 0 { deleted } else {
        deleted.push(Change::Insert { block, offset: start.offset, len: len as usize })
    }
}

// Start and end have already been ordered by the command layer.
#[verifier::spinoff_prover]
#[verifier::rlimit(20)]
fn replacement_stage<H: EditHandler>(
    doc: &Document, start: TextBlockPosition, end: TextBlockPosition, text: String,
) -> (out: Result<(Document, crate::dispatch::ChangeSet), H::Error>)
    requires sound(*doc), code_node(*doc, start.block), start.block == end.block,
        start.offset <= end.offset <= crate::cursor::node_width(doc.arena.nodes@[start.block.0].kind),
    ensures out.is_ok(), sound(out.unwrap().0),
        crate::mixed::same_shape(*doc, out.unwrap().0),
        crate::replacement_frame::frame(*doc, out.unwrap().0, start.block),
        code_node(out.unwrap().0, start.block),
        crate::mixed::maps(*doc, out.unwrap().0, out.unwrap().1.records()),
        out.unwrap().1.records() == replacement_log(start, end, text@.len()),
        plain::content(out.unwrap().0, start.block) == plain::content(*doc, start.block).take(start.offset as int)
            + text@ + plain::content(*doc, start.block).skip(end.offset as int),
        out.unwrap().0.arena.next_id == doc.arena.next_id,
        crate::cursor::node_width(out.unwrap().0.arena.nodes@[start.block.0].kind)
            == crate::cursor::node_width(doc.arena.nodes@[start.block.0].kind)
                - (end.offset - start.offset) + text@.len(),
{
    hide(sound);
    hide(plain::batch);
    hide(plain::result);
    hide(crate::structural_batch::outcome);
    hide(crate::mixed::maps);
    let edits = crate::command_replacement::edits(start, end, text);
    proof {
        reveal_with_fuel(budget, 3);
        reveal_with_fuel(width_from, 3);
        let es = edits@;
        let n = es.len() as int;
        assert forall|i: int| 0 <= i < n implies
            (#[trigger] es[i] == Edit::Delete(BlockSpan { anchor: start, focus: end }) && i == 0)
            || (es[i] == (Edit::InsertText { at: start, text }) && i == n-1) by {}
        assert(code_batch(*doc, es));
        assert(budget(es, n) == 0);
        assert(crate::mixed::batch_targets(*doc, es));
        assert(code_fits(*doc, es));
        assert(code_width(*doc, es, n, start.block)
            == crate::cursor::node_width(doc.arena.nodes@[start.block.0].kind)
                - (end.offset - start.offset) + text@.len());
    }
    let ghost es = edits@;
    let tx = crate::dispatch::Transaction::<H>::collect(edits);
    assert(tx.input() == es);
    let result = tx.stage(doc);
    proof {
        assert(result.is_ok());
        assert forall|i: int| 0 <= i < es.len() implies match #[trigger] es[i] {
            Edit::Delete(span) => span.anchor.block == start.block,
            Edit::InsertText { at, .. } => at.block == start.block,
            _ => false,
        } by {
            assert(es[i] == Edit::Delete(BlockSpan { anchor: start, focus: end })
                || es[i] == (Edit::InsertText { at: start, text }));
        }
        crate::replacement_frame::preserved(*doc, result.unwrap().0, start.block, es, result.unwrap().1.records());
        reveal_with_fuel(crate::mixed::code_history, 3);
        let id = start.block;
        let old = plain::content(*doc, id);
        let values = IMap::new(|k: NodeId| k == id, |k: NodeId| old);
        assert(crate::mixed::tracked(*doc, id, values));
        assert(crate::mixed::seed(*doc, es, values));
        let history = crate::mixed::code_history(values, es, es.len() as int);
        assert(history.1 =~= replacement_log(start, end, text@.len()));
        assert(history.0[id] == plain::content(result.unwrap().0, id));
        let x = start.offset as int;
        let y = end.offset as int;
        assert(x <= y <= old.len());
        let base = old.take(x) + old.skip(y);
        if x == y { assert(base =~= old); }
        assert(base.take(x) =~= old.take(x));
        assert(base.skip(x) =~= old.skip(y));
        assert(history.0[id] =~= old.take(x) + text@ + old.skip(y));
    }
    result
}
}

verus! {
pub(crate) fn replacement_selection<H: EditHandler>(
    doc: &Document, anchor: TextBlockPosition, focus: TextBlockPosition, text: String,
) -> (out: State)
    requires sound(*doc), code_node(*doc, anchor.block), anchor.block == focus.block,
        in_bounds(*doc, anchor), in_bounds(*doc, focus),
    ensures code_node(out.0, anchor.block), ready(out), out.1.anchor == out.1.focus, out.1.focus.block == anchor.block,
        out.1.focus.offset == (if anchor.offset < focus.offset { anchor.offset } else { focus.offset }) + text@.len(),
        out.1.focus.affinity == (if text@.len() > 0 { crate::Affinity::Upstream }
            else if anchor.offset < focus.offset { anchor.affinity } else { focus.affinity }),
        crate::mixed::same_shape(*doc, out.0),
        crate::replacement_frame::frame(*doc, out.0, anchor.block),
        out.0.arena.next_id == doc.arena.next_id,
        ({
            let s = plain::content(*doc, anchor.block);
            let x = anchor.offset as int;
            let y = focus.offset as int;
            plain::content(out.0, anchor.block) ==
                s.take(if x < y { x } else { y }) + text@ + s.skip(if x > y { x } else { y })
        }),
{
    proof {
        span_bounds(*doc, BlockSpan { anchor, focus });
    }
    let positions = crate::command_replacement::local_endpoints(doc, anchor, focus).unwrap();
    replacement_caret::<H>(doc, positions[0], positions[1], text)
}
}

verus! {
proof fn replacement_offset(start: TextBlockPosition, last: TextBlockPosition, len: nat, p: TextBlockPosition)
    requires start.offset <= last.offset, start.offset + len <= usize::MAX,
        p.block == start.block, p.offset == start.offset, p.affinity == crate::Affinity::Downstream,
    ensures end(replacement_log(start, last, len), p).offset == start.offset + len,
{
    reveal_with_fuel(prefix, 3);
    let log = replacement_log(start, last, len);
    if start.offset < last.offset {
        assert(prefix(log, p, 1) == p);
    }
}

fn replacement_caret<H: EditHandler>(
    doc: &Document, start: TextBlockPosition, last: TextBlockPosition, text: String,
) -> (out: State)
    requires sound(*doc), code_node(*doc, start.block), start.block == last.block,
        start.offset <= last.offset, in_bounds(*doc, start), in_bounds(*doc, last),
    ensures crate::mixed::same_shape(*doc, out.0), out.0.arena.next_id == doc.arena.next_id,
        crate::replacement_frame::frame(*doc, out.0, start.block),
        code_node(out.0, start.block), ready(out), out.1.anchor == out.1.focus, out.1.focus.block == start.block,
        out.1.focus.offset == start.offset + text@.len(),
        out.1.focus.affinity == (if text@.len() > 0 { crate::Affinity::Upstream } else { start.affinity }),
        plain::content(out.0, start.block) == plain::content(*doc, start.block).take(start.offset as int)
            + text@ + plain::content(*doc, start.block).skip(last.offset as int),
{
    let len = text.chars().count();
    let (cursor, affinity) = crate::command_replacement::cursor(start, !text.is_empty());
    proof {
        let d = choose|d: Map<u64, nat>| #[trigger] crate::forest::forest(doc.arena.nodes@, d);
        crate::typing::direct_width(*doc, Edit::InsertHardBreak(start), start, start.block, d);
        assert(in_bounds(*doc, cursor));
    }
    let (after, changes) = replacement_stage::<H>(doc, start, last, text).unwrap();
    let mapped = crate::mapping::mapped_cursor(&changes, cursor);
    proof {
        let d = choose|d: Map<u64, nat>| #[trigger] crate::forest::forest(after.arena.nodes@, d);
        crate::typing::direct_width(after, Edit::InsertHardBreak(start), start, start.block, d);
        assert(in_bounds(after, mapped));
        replacement_offset(start, last, text@.len(), cursor);
    }
    let caret = crate::caret::after_mapping(mapped, affinity);
    let direct = crate::command_replacement::splice_cursor(start, len);
    proof { assert(direct == caret.focus); }
    (after, caret)
}
}

verus! {
spec fn typed_text(inputs: Seq<(String, bool)>, n: int) -> Seq<char>
    decreases n,
{
    if n <= 0 { seq![] } else { typed_text(inputs, n-1) + inputs[n-1].0@ }
}

spec fn typed_state(initial: State, inputs: Seq<(String, bool)>, n: int, current: State) -> bool {
    let a = initial.1.anchor;
    let b = initial.1.focus;
    let start = if a.offset < b.offset { a.offset as int } else { b.offset as int };
    let last = if a.offset > b.offset { a.offset as int } else { b.offset as int };
    let old = plain::content(initial.0, a.block);
    let inserted = typed_text(inputs, n);
    &&& ready(current)
    &&& code_node(current.0, a.block)
    &&& current.1.anchor.block == a.block && current.1.focus.block == a.block
    &&& current.0.arena.next_id == initial.0.arena.next_id
    &&& crate::mixed::same_shape(initial.0, current.0)
    &&& crate::replacement_frame::frame(initial.0, current.0, a.block)
    &&& if inserted.len() == 0 { current == initial } else {
        &&& current.1.anchor == current.1.focus
        &&& current.1.focus.offset == start + inserted.len()
        &&& current.1.focus.affinity == crate::Affinity::Upstream
        &&& plain::content(current.0, a.block) == old.take(start) + inserted + old.skip(last)
    }
}

// Each replacement uses the preceding caret. The URL classification can
// vary freely at every step since it cannot affect code block contents.
fn typing_run<H: EditHandler>(initial: State, inputs: Vec<(String, bool)>) -> (out: State)
    requires ready(initial), code_node(initial.0, initial.1.anchor.block),
        initial.1.anchor.block == initial.1.focus.block,
    ensures typed_state(initial, inputs@, inputs.len() as int, out),
{
    proof {
        let doc = initial.0;
        let at = initial.1.anchor;
        let d = choose|d: Map<u64, nat>| #[trigger] crate::forest::forest(doc.arena.nodes@, d);
        crate::typing::direct_width(doc, Edit::InsertHardBreak(at), at, at.block, d);
    }
    let mut current = initial;
    let mut iter = inputs.into_iter();
    let ghost mut n = 0int;
    loop
        invariant
            0 <= n <= inputs@.len(),
            initial.1.anchor.offset <= plain::content(initial.0, initial.1.anchor.block).len(),
            initial.1.focus.offset <= plain::content(initial.0, initial.1.anchor.block).len(),
            typed_state(initial, inputs@, n, current),
            iter.obeys_prophetic_iter_laws(),
            iter.remaining() == inputs@.skip(n),
        decreases inputs@.len() - n,
    {
        let Some((input, url)) = iter.next() else {
            proof { assert(n == inputs@.len()); }
            return current;
        };
        let empty = input.is_empty();
        let selection = current.1;
        let next = crate::input_route::preview::<H>(
            current, selection, selection, input, url, crate::command_input::Intent::Insert,
        ).0;
        if empty {
            proof {
                assert(input == inputs@[n].0);
                assert(typed_text(inputs@, n+1) =~= typed_text(inputs@, n));
                assert(next == current);
                assert(typed_state(initial, inputs@, n+1, next));
                assert(iter.remaining() =~= inputs@.skip(n+1));
                n = n+1;
            }
            current = next;
            continue;
        }
        proof {
            assert(input == inputs@[n].0);
            let a = initial.1.anchor;
            let b = initial.1.focus;
            let start = if a.offset < b.offset { a.offset as int } else { b.offset as int };
            let last = if a.offset > b.offset { a.offset as int } else { b.offset as int };
            let old = plain::content(initial.0, a.block);
            let s = plain::content(current.0, a.block);
            assert(start <= last <= old.len());
            assert(typed_text(inputs@, n+1) == typed_text(inputs@, n) + input@);
            if typed_text(inputs@, n).len() > 0 {
                let x = current.1.focus.offset as int;
                assert(s.take(x) =~= old.take(start) + typed_text(inputs@, n));
                assert(s.skip(x) =~= old.skip(last));
            } else {
                assert(typed_text(inputs@, n) =~= Seq::<char>::empty());
            }
            assert(plain::content(next.0, a.block) =~=
                old.take(start) + typed_text(inputs@, n+1) + old.skip(last));
            crate::mixed::compose_shape(initial.0, current.0, next.0);
            crate::input_route::compose(initial.0, current.0, next.0, a.block);
            assert(typed_state(initial, inputs@, n+1, next));
            assert(iter.remaining() =~= inputs@.skip(n+1));
            n = n+1;
        }
        current = next;
    }
}
}

verus! {
#[verifier::opaque]
spec fn splice_result(doc: Document, start: TextBlockPosition, text: String, staged: State) -> bool {
    &&& crate::mixed::same_shape(doc, staged.0)
    &&& staged.0.arena.next_id == doc.arena.next_id
    &&& code_node(staged.0, start.block)
    &&& staged.1.anchor == staged.1.focus
    &&& staged.1.focus.block == start.block
    &&& staged.1.focus.offset == start.offset + text@.len()
    &&& staged.1.focus.affinity == (if text@.len() > 0 { crate::Affinity::Upstream } else { start.affinity })
}

// Compare the replica request with staging before any replica mutation.
fn splice_preview<H: EditHandler>(
    doc: &Document, start: TextBlockPosition, last: TextBlockPosition,
    body: &str, text: String,
) -> (out: (State, Option<(crate::splice::TextSplice, TextBlockPosition)>))
    requires sound(*doc), code_node(*doc, start.block), start.block == last.block,
        start.offset <= last.offset, in_bounds(*doc, start), in_bounds(*doc, last),
        body@ == plain::content(*doc, start.block),
    ensures ready(out.0), splice_result(*doc, start, text, out.0),
        out.1.is_some() == (last.offset - start.offset < body@.len()),
        out.1.is_some() ==> ({
            let (splice, caret) = out.1.unwrap();
            let result = plain::content(out.0.0, start.block);
            &&& caret == out.0.1.anchor && caret == out.0.1.focus
            &&& splice.range.start == start.offset && splice.range.end == last.offset
            &&& splice.insert@ == text@
            &&& result == body@.take(splice.range.start as int)
                + splice.insert@ + body@.skip(splice.range.end as int)
            &&& result.len() > splice.insert@.len()
        }),
{
    proof {
        reveal(splice_result);
        let d = choose|d: Map<u64, nat>| #[trigger] crate::forest::forest(doc.arena.nodes@, d);
        crate::typing::direct_width(*doc, Edit::InsertHardBreak(start), start, start.block, d);
    }
    let staged = replacement_caret::<H>(doc, start, last, text.clone());
    if crate::command_replacement::partial(body, start.offset, last.offset) {
        let request = crate::command_replacement::direct_splice(start, last, text).unwrap();
        (staged, Some(request))
    } else {
        (staged, None)
    }
}
}

verus! {
// The editor passes this range and input to the current replica revision.
fn splice_request<H: EditHandler>(
    doc: &Document, start: TextBlockPosition, last: TextBlockPosition,
    body: &str, text: String, order: &[(crate::element::ElementId, usize)],
) -> (out: (State, crate::element::TextEdit))
    requires sound(*doc), code_node(*doc, start.block), start.block == last.block,
        start.offset <= last.offset <= body@.len(), in_bounds(*doc, start), in_bounds(*doc, last),
        body@ == plain::content(*doc, start.block),
        last.offset - start.offset < body@.len(),
        crate::visible::indexed(order@), crate::visible::length(order@) == body@.len(),
    ensures ready(out.0), splice_result(*doc, start, text, out.0),
        match out.1 {
            crate::element::TextEdit::Replace { insert_after, deletes, text: inserted } => {
                &&& inserted@ == text@
                &&& plain::content(out.0.0, start.block) ==
                    body@.take(start.offset as int) + inserted@ + body@.skip(last.offset as int)
                &&& insert_after.is_some() == (start.offset > 0)
                &&& insert_after.is_some() ==> crate::visible::represents(
                    order@, start.offset - 1, insert_after.unwrap())
                &&& crate::element::valid(deletes@)
                &&& crate::visible::slice(order@, start.offset as int, last.offset as int,
                    crate::element::expand(deletes@))
            },
            _ => false,
        },
{
    let (preview, request) = splice_preview::<H>(doc, start, last, body, text);
    let (splice, _) = request.unwrap();
    let edit = crate::visible::head_replace(order, splice.range, splice.insert).unwrap();
    (preview, edit)
}
}

verus! {
// Build the current index and rendered body from aligned replica runs.
fn splice_from_runs<H: EditHandler>(
    doc: &Document, start: TextBlockPosition, last: TextBlockPosition,
    text: String,
    runs: &[(crate::element::ElementId, usize, bool)], parts: Vec<(bool, &str)>,
) -> (out: (State, crate::element::TextEdit, Vec<(crate::element::ElementId, usize)>))
    requires sound(*doc), code_node(*doc, start.block), start.block == last.block,
        start.offset <= last.offset <= plain::content(*doc, start.block).len(),
        crate::visible::rendered(parts@, parts.len() as int) == plain::content(*doc, start.block),
        last.offset - start.offset < plain::content(*doc, start.block).len(),
        crate::visible_index::aligned(runs@, parts@),
        forall|j: int| 0 <= j < runs.len() ==>
            crate::visible_index::bounded((#[trigger] runs@[j]).0, runs@[j].1),
    ensures ready(out.0), splice_result(*doc, start, text, out.0),
        crate::visible::indexed(out.2@),
        crate::visible::length(out.2@) == plain::content(*doc, start.block).len(),
        out.2.len() == runs.len(),
        forall|j: int| 0 <= j < runs.len() ==> (#[trigger] out.2@[j]).0 == runs@[j].0
            && out.2@[j].1 == crate::visible_index::count(runs@, j+1),
        match out.1 {
            crate::element::TextEdit::Replace { insert_after, deletes, text: inserted } => {
                &&& inserted@ == text@
                &&& plain::content(out.0.0, start.block) ==
                    plain::content(*doc, start.block).take(start.offset as int) + inserted@
                    + plain::content(*doc, start.block).skip(last.offset as int)
                &&& insert_after.is_some() == (start.offset > 0)
                &&& insert_after.is_some() ==> crate::visible::represents(
                    out.2@, start.offset - 1, insert_after.unwrap())
                &&& crate::element::valid(deletes@)
                &&& crate::visible::slice(out.2@, start.offset as int, last.offset as int,
                    crate::element::expand(deletes@))
            },
            _ => false,
        },
{
    let (order, body) = crate::visible_index::materialize(runs, parts);
    proof {
        let m = doc.arena.nodes@;
        let node = start.block;
        let d = choose|d: Map<u64, nat>| #[trigger] crate::forest::forest(m, d);
        assert(m.dom().len() > 0);
        assert(crate::traversal::advance(m, seq![node], false) =~= Seq::<NodeId>::empty());
        reveal_with_fuel(crate::cursor::pending_width, 2);
        assert(crate::cursor::subtree_width(m, node) == body@.len());
        assert(in_bounds(*doc, start) && in_bounds(*doc, last));
    }
    let (preview, edit) = splice_request::<H>(
        doc, start, last, body.as_str(), text, &order,
    );
    (preview, edit, order)
}
}

use crate::element::{ElementId, OperationId, TextEdit};
use crate::run_map::Runs;
use vstd::std_specs::btree::btree_map_wf;

verus! {
// Follow an empty insertion through a partial code-block splice. The
// initial agreement is between the editor and the actual replica forest.
fn direct_deletion<H: EditHandler>(
    doc: &Document, start: TextBlockPosition, last: TextBlockPosition,
    runs: &std::collections::BTreeMap<ElementId, crate::run::Run>, roots: &[ElementId],
    groups: &crate::undo::UndoneGroups<OperationId, (u64, OperationId)>,
    Ghost(states): Ghost<Seq<Runs>>, Ghost(op): Ghost<OperationId>,
) -> (out: (State, TextEdit))
    requires sound(*doc), code_node(*doc, start.block), start.block == last.block,
        start.offset <= last.offset <= plain::content(*doc, start.block).len(),
        last.offset - start.offset < plain::content(*doc, start.block).len(),
        btree_map_wf(runs), crate::attachment::forest(runs@, roots@), groups.well_formed(),
        crate::reindex::representable(runs@, roots@, groups),
        crate::scalar_text::text(runs@, roots@, groups) == plain::content(*doc, start.block),
    ensures ready(out.0), out.0.1.anchor == start, out.0.1.focus == start,
        crate::mixed::same_shape(*doc, out.0.0), out.0.0.arena.next_id == doc.arena.next_id,
        plain::content(out.0.0, start.block) == plain::content(*doc, start.block).take(start.offset as int)
            + plain::content(*doc, start.block).skip(last.offset as int),
        match out.1 {
            TextEdit::Replace { deletes, text, .. } => {
                let b = states.last();
                &&& text@.len() == 0
                &&& crate::mark_path::follows(states, runs@, roots@, deletes@, op) ==> {
                    &&& crate::attachment::forest(b, roots@)
                    &&& crate::reindex::representable(b, roots@, groups)
                    &&& crate::scalar_text::text(b, roots@, groups) == if groups.inactive(op) {
                        plain::content(*doc, start.block)
                    } else { plain::content(out.0.0, start.block) }
                }
            },
            _ => false,
        },
{
    let body = crate::head_query::read(runs, roots, groups);
    proof {
        let m = doc.arena.nodes@;
        let node = start.block;
        let d = choose|d: Map<u64, nat>| #[trigger] crate::forest::forest(m, d);
        assert(m.dom().len() > 0);
        assert(crate::traversal::advance(m, seq![node], false) =~= Seq::<NodeId>::empty());
        reveal_with_fuel(crate::cursor::pending_width, 2);
        assert(crate::cursor::subtree_width(m, node) == body@.len());
        assert(in_bounds(*doc, start) && in_bounds(*doc, last));
    }
    let (preview, request) = splice_preview::<H>(doc, start, last, body.as_str(), String::new());
    let (splice, _) = request.unwrap();
    proof {
        reveal(splice_result);
        assert(splice.insert@ =~= seq![]);
        assert(body@.take(start.offset as int) + splice.insert@ =~= body@.take(start.offset as int));
    }
    let edit = crate::mark_query::deletion(runs, roots, groups, splice.range, splice.insert, Ghost(states), Ghost(op));
    (preview, edit.unwrap())
}
}

#[path = "tail_editor.rs"]
mod tail_editor;
