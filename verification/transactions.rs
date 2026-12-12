// Compose calls to the production transaction entry point. A rejected
// transaction contributes no records, even if earlier edits in it succeeded.
use crate::{BlockSpan, Document, Edit, NodeId, TextBlockPosition,
    remap::{Change, admissible, prefix, valid}, trace::{replacement_block, single_replace},
    validation::span_bounds, wrap::{EditHandler, sound},
    wrapping::{budget, in_bounds, only_wrap, preserve_positions}};
use vstd::prelude::*;

verus! {
type State = (Document, BlockSpan);
type Log = Seq<Change>;
type Outcome<X> = Result<Vec<Change>, X>;

spec fn ready(s: State) -> bool {
    sound(s.0) && in_bounds(s.0, s.1.anchor) && in_bounds(s.0, s.1.focus)
}

spec fn supported(doc: Document, edits: Seq<Edit>) -> bool {
    if single_replace(edits) {
        exists|block: NodeId| #[trigger] replacement_block(doc, edits[0], block)
    } else {
        &&& forall|i: int| 0 <= i < edits.len() ==> only_wrap(#[trigger] edits[i])
        &&& doc.arena.next_id + budget(edits, edits.len() as int) <= u64::MAX
    }
}

spec fn records<X>(result: Outcome<X>) -> Log {
    match result { Ok(cs) => cs@, Err(_) => seq![] }
}

spec fn end(cs: Log, p: TextBlockPosition) -> TextBlockPosition {
    prefix(cs, p, cs.len() as int)
}

spec fn carries(a: State, b: State, cs: Log) -> bool {
    &&& ready(b)
    &&& b.1.anchor == end(cs, a.1.anchor)
    &&& b.1.focus == end(cs, a.1.focus)
    &&& forall|p: TextBlockPosition| #[trigger] in_bounds(a.0, p) ==> {
        &&& admissible(cs, p)
        &&& in_bounds(b.0, end(cs, p))
        &&& end(cs, p).block == p.block && end(cs, p).affinity == p.affinity
    }
}

// Package the two mutable outputs so a sequence can refer to each call's
// actual postcondition, including the original error or returned log.
fn invoke<H: EditHandler>(s: State, edits: Vec<Edit>) -> (out: (State, Outcome<H::Error>))
    requires ready(s), supported(s.0, edits@),
    ensures carries(s, out.0, records(out.1)), out.1.is_err() ==> out.0 == s,
{
    // Use the verified transaction contract without unfolding tree internals.
    hide(sound);
    hide(replacement_block);
    hide(budget);
    hide(crate::wrapping::unchanged);
    hide(crate::trace::replaced);
    hide(crate::tree::same_nodes);
    let (mut doc, mut span) = s;
    proof { span_bounds(doc, span); }
    let result = doc.apply_edits::<H>(edits, Some(&mut span));
    proof {
        span_bounds(doc, span);
        if result.is_ok() && !single_replace(edits@) {
            preserve_positions(s.0, doc);
        }
        let cs = records(result);
        assert forall|p: TextBlockPosition| #[trigger] in_bounds(s.0, p) implies {
            &&& admissible(cs, p)
            &&& in_bounds(doc, end(cs, p))
            &&& end(cs, p).block == p.block && end(cs, p).affinity == p.affinity
        } by {
            if result.is_ok() && single_replace(edits@) {
                assert(crate::trace::mapped_replacement(s.0, doc, edits@[0], cs, p));
            } else {
                assert(cs.len() == 0);
            }
        }
    }
    ((doc, span), result)
}

proof fn left(a: Log, b: Log, p: TextBlockPosition, i: int)
    requires 0 <= i <= a.len(),
    ensures prefix(a + b, p, i) == prefix(a, p, i),
    decreases i,
{
    if i > 0 {
        left(a, b, p, i-1);
        assert((a+b)[i-1] == a[i-1]);
    }
}

proof fn right(a: Log, b: Log, p: TextBlockPosition, i: int)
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
    assert forall|p: TextBlockPosition| #[trigger] in_bounds(a.0, p) implies {
        &&& admissible(x+y, p)
        &&& in_bounds(c.0, end(x+y, p))
        &&& end(x+y, p).block == p.block && end(x+y, p).affinity == p.affinity
    } by {
        let q = end(x, p);
        assert(in_bounds(b.0, q));
        right(x, y, p, y.len() as int);
        assert forall|i: int| 0 <= i < (x+y).len() implies
            #[trigger] valid(prefix(x+y, p, i), (x+y)[i]) by {
            if i < x.len() {
                left(x, y, p, i);
                assert(valid(prefix(x, p, i), x[i]));
            } else {
                right(x, y, p, i-x.len());
                assert(valid(prefix(y, q, i-x.len()), y[i-x.len()]));
            }
        }
    }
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
        forall|i: int| 0 <= i < edits.len() ==> supported(states[i].0, #[trigger] edits[i]@),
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
