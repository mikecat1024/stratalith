use crate::{Document, Edit, NodeId, remap::{Change, common_ends}, TextBlockPosition};
use vstd::prelude::*;

verus! {
// Prefix matching has priority when the common ends would overlap.
proof fn ordered(a: Seq<char>, b: Seq<char>, p: int, s: int, q: int, t: int)
    requires common_ends(a, b, p, s), common_ends(a, b, q, t),
    ensures q <= p, t <= s,
{
    if q > p {
        assert(a.take(q)[p] == a[p]);
        assert(b.take(q)[p] == b[p]);
    }
    if t > s {
        assert(a.skip(a.len()-t)[t-s-1] == a[a.len()-s-1]);
        assert(b.skip(b.len()-t)[t-s-1] == b[b.len()-s-1]);
        if p > q {
            assert(a.take(p)[q] == a[q]);
            assert(b.take(p)[q] == b[q]);
        }
    }
}

pub(crate) open spec fn ends(a: Seq<char>, b: Seq<char>) -> (usize, usize) {
    choose|pair: (usize, usize)| #[trigger] common_ends(a, b, pair.0 as int, pair.1 as int)
}

pub(crate) open spec fn log(id: NodeId, a: Seq<char>, b: Seq<char>) -> Seq<Change> {
    let (p, s) = ends(a, b);
    let removed = if a.len() > p + s {
        seq![Change::Delete { block: id, start: p, end: (a.len()-s) as usize }]
    } else { seq![] };
    if b.len() > p + s {
        removed.push(Change::Insert { block: id, offset: p, len: (b.len()-p-s) as usize })
    } else { removed }
}

proof fn recorded(id: NodeId, a: Seq<char>, b: Seq<char>, cs: Seq<Change>)
    requires a.len() <= usize::MAX, b.len() <= usize::MAX,
        crate::text::recorded(Some(TextBlockPosition {
            block: id, offset: 0, affinity: crate::Affinity::Downstream,
        }), a, b, seq![], cs),
    ensures cs == log(id, a, b), common_ends(a, b, ends(a, b).0 as int, ends(a, b).1 as int),
{
    let at = TextBlockPosition { block: id, offset: 0, affinity: crate::Affinity::Downstream };
    let (p, s) = choose|p: usize, s: usize|
        #[trigger] common_ends(a, b, p as int, s as int)
        && cs == crate::remap::replacement_records(seq![], at, p,
            (a.len()-p) as usize, (b.len()-p) as usize, s);
    assert(exists|pair: (usize, usize)| #[trigger] common_ends(a, b, pair.0 as int, pair.1 as int)) by {
        let pair = (p, s);
        assert(common_ends(a, b, pair.0 as int, pair.1 as int));
    }
    let (q, t) = ends(a, b);
    ordered(a, b, p as int, s as int, q as int, t as int);
    ordered(a, b, q as int, t as int, p as int, s as int);
    assert(cs =~= log(id, a, b));
}

pub(crate) proof fn code_write(
    before: Document, after: Document, id: NodeId, text: String, cs: Seq<Change>,
)
    requires crate::wrap::sound(before), crate::mixed::code_node(before, id),
        crate::plain::content(before, id).len() <= usize::MAX, text@.len() <= usize::MAX,
        crate::trace::write_result(before, after, Edit::ReplaceNodeText { node: id, text }, Some(cs)),
    ensures cs == log(id, crate::plain::content(before, id), text@),
        crate::plain::content(after, id) == text@,
        common_ends(crate::plain::content(before, id), text@,
            ends(crate::plain::content(before, id), text@).0 as int,
            ends(crate::plain::content(before, id), text@).1 as int),
{
    let m = before.arena.nodes@;
    let d = choose|d: Map<u64, nat>| #[trigger] crate::forest::forest(m, d);
    assert(m.dom().len() > 0);
    assert(crate::ancestor::nearest(m, d, id) == Some(id));
    assert(crate::cursor::lookup(m, id, Some(id)) == Some(0nat));
    recorded(id, crate::plain::content(before, id), text@, cs);
}
}

verus! {
// Change records store lengths only. Read the inserted characters from
// the replacement argument, using the offset and length in the record.
spec fn fits(s: Seq<char>, target: Seq<char>, id: NodeId, c: Change) -> bool {
    match c {
        Change::Delete { block, start, end } => block == id && start < end <= s.len(),
        Change::Insert { block, offset, len } => block == id && offset <= s.len()
            && len > 0 && offset + len <= target.len() && s.len() + len <= usize::MAX,
        _ => false,
    }
}

spec fn apply_record(s: Seq<char>, target: Seq<char>, c: Change) -> Seq<char> {
    match c {
        Change::Delete { start, end, .. } => s.take(start as int) + s.skip(end as int),
        Change::Insert { offset, len, .. } => s.take(offset as int)
            + target.subrange(offset as int, offset + len) + s.skip(offset as int),
        _ => s,
    }
}

spec fn replay(a: Seq<char>, target: Seq<char>, cs: Seq<Change>, n: int) -> Seq<char>
    decreases n,
{
    if n <= 0 { a } else { apply_record(replay(a, target, cs, n-1), target, cs[n-1]) }
}

proof fn replay_log(id: NodeId, a: Seq<char>, b: Seq<char>)
    requires a.len() <= usize::MAX, b.len() <= usize::MAX,
        common_ends(a, b, ends(a, b).0 as int, ends(a, b).1 as int),
    ensures ({
        let cs = log(id, a, b);
        &&& cs.len() <= 2
        &&& replay(a, b, cs, cs.len() as int) == b
        &&& forall|i: int| 0 <= i < cs.len() ==> fits(replay(a, b, cs, i), b, id, #[trigger] cs[i])
    }),
{
    let (p, s) = ends(a, b);
    let cs = log(id, a, b);
    let d = if a.len() > p + s { 1int } else { 0int };
    let middle = replay(a, b, cs, d);
    reveal_with_fuel(replay, 3);
    assert(middle =~= b.take(p as int) + b.skip(b.len()-s));
    assert(middle.take(p as int) =~= b.take(p as int));
    assert(middle.skip(p as int) =~= b.skip(b.len()-s));
    if d == 1 {
        assert(fits(a, b, id, cs[0]));
    }
    if b.len() > p + s {
        assert(cs.len() == d+1);
        assert(fits(middle, b, id, cs[d]));
        assert(replay(a, b, cs, d+1) == apply_record(middle, b, cs[d]));
        assert(apply_record(middle, b, cs[d]) =~= b);
    } else {
        assert(middle =~= b);
    }
    assert forall|i: int| 0 <= i < cs.len() implies
        fits(replay(a, b, cs, i), b, id, #[trigger] cs[i]) by {
        assert(i == 0 || i == d);
    }
}

proof fn replay_code_write(
    before: Document, after: Document, id: NodeId, text: String, cs: Seq<Change>,
)
    requires crate::wrap::sound(before), crate::mixed::code_node(before, id),
        crate::plain::content(before, id).len() <= usize::MAX, text@.len() <= usize::MAX,
        crate::trace::write_result(before, after, Edit::ReplaceNodeText { node: id, text }, Some(cs)),
    ensures ({
        let a = crate::plain::content(before, id);
        &&& cs.len() <= 2
        &&& replay(a, text@, cs, cs.len() as int) == crate::plain::content(after, id)
        &&& count(a.len(), cs, cs.len() as int) == crate::plain::content(after, id).len()
        &&& forall|i: int| 0 <= i < cs.len() ==>
            fits(replay(a, text@, cs, i), text@, id, #[trigger] cs[i])
    }),
{
    code_write(before, after, id, text, cs);
    replay_log(id, crate::plain::content(before, id), text@);
    count_prefix(crate::plain::content(before, id), text@, id, cs, cs.len() as int);
}
}

verus! {
spec fn count(initial: nat, cs: Seq<Change>, n: int) -> int
    decreases n,
{
    if n <= 0 { initial as int } else {
        let prior = count(initial, cs, n-1);
        match cs[n-1] {
            Change::Delete { start, end, .. } => prior - (end - start),
            Change::Insert { len, .. } => prior + len,
            _ => prior,
        }
    }
}

proof fn count_prefix(a: Seq<char>, b: Seq<char>, id: NodeId, cs: Seq<Change>, n: int)
    requires a.len() <= usize::MAX, 0 <= n <= cs.len(),
        forall|i: int| 0 <= i < cs.len() ==> fits(replay(a, b, cs, i), b, id, #[trigger] cs[i]),
    ensures replay(a, b, cs, n).len() == count(a.len(), cs, n),
        0 <= count(a.len(), cs, n) <= usize::MAX,
    decreases n,
{
    if n > 0 {
        count_prefix(a, b, id, cs, n-1);
        assert(fits(replay(a, b, cs, n-1), b, id, cs[n-1]));
        match cs[n-1] {
            Change::Delete { .. } => {},
            Change::Insert { .. } => {},
            _ => { assert(false); },
        }
    }
}
}

verus! {
spec fn recovers(a: Seq<char>, b: Seq<char>, id: NodeId, cs: Seq<Change>) -> bool {
    &&& replay(a, b, cs, cs.len() as int) == b
    &&& count(a.len(), cs, cs.len() as int) == b.len()
    &&& forall|i: int| 0 <= i < cs.len() ==> fits(replay(a, b, cs, i), b, id, #[trigger] cs[i])
}

proof fn replay_typed(a: Document, b: Document, e: Edit, cs: Seq<Change>,
    at: TextBlockPosition, input: Seq<char>)
    requires crate::mixed::typed(a, b, e, cs), crate::typing::insertion(e) == Some((at, input)),
        crate::plain::plain(a, at.block),
        crate::plain::content(a, at.block).len() + input.len() <= usize::MAX,
    ensures cs.len() <= 1,
        recovers(crate::plain::content(a, at.block), crate::plain::content(b, at.block), at.block, cs),
        crate::plain::content(b, at.block).subrange(at.offset as int, at.offset + input.len()) == input,
{
    let id = at.block;
    let s = crate::plain::content(a, id);
    let t = crate::plain::content(b, id);
    let leaf = crate::plain::leaf(a, id);
    assert(crate::typing::target(a, e, at) == Some(leaf));
    assert(at.offset <= s.len());
    if input.len() > 0 {
        assert(crate::plain::leaf(b, id) == leaf);
        assert(t == s.take(at.offset as int) + input + s.skip(at.offset as int));
        assert(fits(s, t, id, cs[0]));
    }
    assert(t.subrange(at.offset as int, at.offset + input.len()) =~= input);
    reveal_with_fuel(replay, 2);
    reveal_with_fuel(count, 2);
}

proof fn replay_deleted(a: Document, b: Document, span: crate::BlockSpan, cs: Seq<Change>)
    requires crate::mixed::deleted(a, b, span, cs),
    ensures cs.len() <= 1, recovers(crate::plain::content(a, span.anchor.block),
        crate::plain::content(b, span.anchor.block), span.anchor.block, cs),
{
    let id = span.anchor.block;
    let s = crate::plain::content(a, id);
    let t = crate::plain::content(b, id);
    reveal_with_fuel(replay, 2);
    reveal_with_fuel(count, 2);
    if span.anchor.offset != span.focus.offset {
        assert(crate::mixed::code_node(b, id));
        assert(fits(s, t, id, cs[0]));
        assert(replay(s, t, cs, 1) == t);
    }
}

spec fn direct_edit(a: Document, e: Edit, id: NodeId) -> bool {
    match crate::typing::insertion(e) {
        Some((at, input)) => at.block == id && crate::plain::plain(a, id)
            && crate::plain::content(a, id).len() + input.len() <= usize::MAX,
        None => match e {
            Edit::Delete(span) => span.anchor.block == id,
            Edit::ReplaceNodeText { node, text } => node == id && crate::mixed::code_node(a, id)
                && crate::plain::content(a, id).len() <= usize::MAX && text@.len() <= usize::MAX,
            _ => false,
        },
    }
}

proof fn replay_staged<H: crate::wrap::EditHandler>(
    a: crate::tree::Staged, b: crate::tree::Staged, e: Edit, id: NodeId,
)
    requires crate::wrap::sound(a.document), direct_edit(a.document, e, id),
        crate::tree::Staged::apply::<H>.ensures((a, e), Ok(b)),
    ensures ({
        let cs = b.changes@.skip(a.changes@.len() as int);
        &&& b.changes@ == a.changes@ + cs
        &&& cs.len() <= 2
        &&& recovers(crate::plain::content(a.document, id), crate::plain::content(b.document, id), id, cs)
    }),
{
    let cs = b.changes@.skip(a.changes@.len() as int);
    if let Some((at, input)) = crate::typing::insertion(e) {
        replay_typed(a.document, b.document, e, cs, at, input);
    } else if let Edit::Delete(span) = e {
        replay_deleted(a.document, b.document, span, cs);
    } else if let Edit::ReplaceNodeText { text, .. } = e {
        replay_code_write(a.document, b.document, id, text, cs);
    }
}
}

use crate::tree::Staged;

verus! {
// For typing the input is already the inserted slice. Only replacement
// needs to extract a slice from a larger argument.
spec fn from_input(s: Seq<char>, e: Edit, cs: Seq<Change>) -> Seq<char> {
    if let Some((_, input)) = crate::typing::insertion(e) {
        if cs.len() == 0 { s }
        else if let Change::Insert { offset, .. } = cs[0] {
            s.take(offset as int) + input + s.skip(offset as int)
        } else { s }
    } else if let Edit::ReplaceNodeText { text, .. } = e {
        replay(s, text@, cs, cs.len() as int)
    } else {
        replay(s, seq![], cs, cs.len() as int)
    }
}

spec fn record_count(s: Seq<char>, e: Edit) -> nat {
    match e {
        Edit::ReplaceNodeText { node, text } => log(node, s, text@).len(),
        _ => crate::mixed::code_delta(e).len(),
    }
}

proof fn replay_input<H: crate::wrap::EditHandler>(a: Staged, b: Staged, e: Edit, id: NodeId)
    requires crate::wrap::sound(a.document), direct_edit(a.document, e, id),
        Staged::apply::<H>.ensures((a, e), Ok(b)),
    ensures ({
        let cs = b.changes@.skip(a.changes@.len() as int);
        &&& b.changes@ == a.changes@ + cs
        &&& cs.len() <= 2
        &&& cs.len() == record_count(crate::plain::content(a.document, id), e)
        &&& from_input(crate::plain::content(a.document, id), e, cs)
            == crate::plain::content(b.document, id)
    }),
{
    let cs = b.changes@.skip(a.changes@.len() as int);
    let s = crate::plain::content(a.document, id);
    let t = crate::plain::content(b.document, id);
    replay_staged::<H>(a, b, e, id);
    if let Some((at, input)) = crate::typing::insertion(e) {
        replay_typed(a.document, b.document, e, cs, at, input);
        if input.len() > 0 {
            assert(cs[0] == Change::Insert { block: id, offset: at.offset, len: input.len() as usize });
            assert(replay(s, t, cs, 1) == apply_record(s, t, cs[0])) by { reveal_with_fuel(replay, 2); }
        }
    } else if let Edit::Delete(span) = e {
        replay_deleted(a.document, b.document, span, cs);
        if cs.len() == 1 {
            assert(cs[0] is Delete);
            assert(replay(s, seq![], cs, 1) == replay(s, t, cs, 1)) by { reveal_with_fuel(replay, 2); }
        }
    } else if let Edit::ReplaceNodeText { text, .. } = e {
        code_write(a.document, b.document, id, text, cs);
        replay_code_write(a.document, b.document, id, text, cs);
    }
}

spec fn rebuild(s: Seq<char>, es: Seq<Edit>, logs: Seq<Seq<Change>>, n: int) -> Seq<char>
    decreases n,
{
    if n <= 0 { s } else { from_input(rebuild(s, es, logs, n-1), es[n-1], logs[n-1]) }
}

spec fn flatten(logs: Seq<Seq<Change>>, n: int) -> Seq<Change>
    decreases n,
{
    if n <= 0 { seq![] } else { flatten(logs, n-1) + logs[n-1] }
}

spec fn deltas(xs: Seq<Staged>) -> Seq<Seq<Change>> {
    Seq::new((xs.len()-1) as nat, |i: int| xs[i+1].changes@.skip(xs[i].changes@.len() as int))
}

proof fn replay_prefix<H: crate::wrap::EditHandler>(
    start: Staged, xs: Seq<Staged>, es: Seq<Edit>, id: NodeId, n: int,
)
    requires crate::stage::prefix(start, es, Staged::apply::<H>, xs), 0 <= n < xs.len(),
        crate::wrap::sound(start.document),
        forall|i: int| 0 <= i < n ==> direct_edit(xs[i].document, #[trigger] es[i], id),
    ensures
        crate::wrap::sound(xs[n].document),
        xs[n].changes@ == start.changes@ + flatten(deltas(xs), n),
        flatten(deltas(xs), n).len() <= 2*n,
        rebuild(crate::plain::content(start.document, id), es, deltas(xs), n)
            == crate::plain::content(xs[n].document, id),
    decreases n,
{
    hide(direct_edit);
    hide(from_input);
    hide(crate::plain::content);
    if n == 0 {
        assert(start.changes@ + Seq::<Change>::empty() =~= start.changes@);
    } else {
        replay_prefix::<H>(start, xs, es, id, n-1);
        let a = xs[n-1];
        let b = xs[n];
        assert(Staged::apply::<H>.ensures((a, es[n-1]), Ok(b)));
        replay_input::<H>(a, b, es[n-1], id);
        let log = deltas(xs);
        assert(log[n-1] == b.changes@.skip(a.changes@.len() as int));
        assert((start.changes@ + flatten(log, n-1)) + log[n-1] =~= start.changes@ + flatten(log, n));
    }
}
}

verus! {
// Consume the flat record stream using only the text reconstructed so far
// and the next edit. The second result is the next unread record index.
spec fn read_flat(s: Seq<char>, es: Seq<Edit>, cs: Seq<Change>, n: int) -> (Seq<char>, int)
    decreases n,
{
    if n <= 0 { (s, 0int) } else {
        let (prior, pos) = read_flat(s, es, cs, n-1);
        let next = pos + record_count(prior, es[n-1]);
        (from_input(prior, es[n-1], cs.subrange(pos, next)), next)
    }
}

proof fn flat_parts(initial: Seq<Change>, a: Seq<Change>, b: Seq<Change>,
    delta: Seq<Change>, tail: Seq<Change>)
    requires initial.len() <= a.len(), b == a + delta, initial + a.skip(initial.len() as int) == a,
    ensures ({
        let stream = b.skip(initial.len() as int) + tail;
        let pos = a.len() - initial.len();
        &&& stream == a.skip(initial.len() as int) + (delta + tail)
        &&& pos + delta.len() + tail.len() == stream.len()
        &&& stream.subrange(pos, pos + delta.len()) == delta
        &&& initial + stream.take(pos + delta.len()) == b
    }),
{
    let stream = b.skip(initial.len() as int) + tail;
    let pos = a.len() - initial.len();
    assert(stream =~= a.skip(initial.len() as int) + (delta + tail));
    assert(stream.subrange(pos, pos + delta.len()) =~= delta);
    assert(initial + stream.take(pos + delta.len()) =~= b);
}

#[verifier::spinoff_prover]
proof fn replay_flat<H: crate::wrap::EditHandler>(
    start: Staged, xs: Seq<Staged>, es: Seq<Edit>, id: NodeId, n: int, tail: Seq<Change>,
)
    requires crate::stage::prefix(start, es, Staged::apply::<H>, xs), 0 <= n < xs.len(),
        crate::wrap::sound(start.document),
        forall|i: int| 0 <= i < n ==> direct_edit(xs[i].document, #[trigger] es[i], id),
    ensures ({
        let stream = xs[n].changes@.skip(start.changes@.len() as int) + tail;
        let text = crate::plain::content(start.document, id);
        &&& forall|i: int| 0 <= i <= n ==> {
            let result = #[trigger] read_flat(text, es, stream, i);
            &&& result.0 == crate::plain::content(xs[i].document, id)
            &&& 0 <= result.1 <= stream.len()
            &&& start.changes@ + stream.take(result.1) == xs[i].changes@
        }
        &&& read_flat(text, es, stream, n).1 + tail.len() == stream.len()
    }),
    decreases n,
{
    hide(direct_edit);
    hide(from_input);
    hide(record_count);
    hide(crate::plain::content);
    let base = start.changes@.len() as int;
    let stream = xs[n].changes@.skip(base) + tail;
    let text = crate::plain::content(start.document, id);
    if n == 0 {
        assert(start.changes@ + stream.take(0) =~= start.changes@);
        assert(read_flat(text, es, stream, 0) == (text, 0int));
    } else {
        let a = xs[n-1];
        let b = xs[n];
        let delta = b.changes@.skip(a.changes@.len() as int);
        replay_prefix::<H>(start, xs, es, id, n-1);
        assert(Staged::apply::<H>.ensures((a, es[n-1]), Ok(b)));
        replay_input::<H>(a, b, es[n-1], id);
        replay_flat::<H>(start, xs, es, id, n-1, delta + tail);
        assert(a.changes@.skip(base) =~= flatten(deltas(xs), n-1));
        flat_parts(start.changes@, a.changes@, b.changes@, delta, tail);
        let previous = a.changes@.skip(base) + (delta + tail);
        assert(stream == previous);
        let prior = read_flat(text, es, stream, n-1);
        assert(prior.0 == crate::plain::content(a.document, id));
        assert(prior.1 + delta.len() + tail.len() == stream.len());
        let next = prior.1 + delta.len();
        assert(stream.subrange(prior.1, next) == delta);
        assert(start.changes@ + stream.take(next) == b.changes@);
        assert(read_flat(text, es, stream, n) == (crate::plain::content(b.document, id), next));
        assert forall|i: int| 0 <= i <= n implies {
            let result = #[trigger] read_flat(text, es, stream, i);
            &&& result.0 == crate::plain::content(xs[i].document, id)
            &&& 0 <= result.1 <= stream.len()
            &&& start.changes@ + stream.take(result.1) == xs[i].changes@
        } by {
            if i < n {
                assert(read_flat(text, es, previous, i) == read_flat(text, es, stream, i));
            }
        }
    }
}
}

use crate::mixed::{Texts, code_node, code_history, code_batch, origin, exact_prefix};
use crate::plain::content;

verus! {
pub(crate) closed spec fn initial_texts(doc: Document) -> Texts {
    IMap::new(|id: NodeId| code_node(doc, id), |id: NodeId| content(doc, id))
}

spec fn destination(e: Edit) -> Option<NodeId> {
    match crate::typing::insertion(e) {
        Some((at, _)) => Some(at.block),
        None => match e {
            Edit::Delete(span) => Some(span.anchor.block),
            Edit::ReplaceNodeText { node, .. } => Some(node),
            _ => None,
        },
    }
}

pub(crate) closed spec fn read_blocks(v: Texts, es: Seq<Edit>, cs: Seq<Change>, n: int) -> (Texts, int)
    decreases n,
{
    if n <= 0 { (v, 0int) } else {
        let (prior, pos) = read_blocks(v, es, cs, n-1);
        let e = es[n-1];
        if let Some(id) = destination(e) {
            let next = pos + record_count(prior[id], e);
            (prior.insert(id, from_input(prior[id], e, cs.subrange(pos, next))), next)
        } else { (prior, pos) }
    }
}

proof fn replay_block_step<H: crate::wrap::EditHandler>(
    doc: Document, start: Staged, xs: Seq<Staged>, es: Seq<Edit>, i: int, id: NodeId,
)
    requires code_batch(doc, es), origin(doc, start), destination(es[i]) == Some(id),
        crate::stage::prefix(start, es, Staged::apply::<H>, xs), 0 <= i < xs.len()-1,
    ensures ({
        let a = xs[i];
        let b = xs[i+1];
        let cs = b.changes@.skip(a.changes@.len() as int);
        let s = content(a.document, id);
        &&& code_node(doc, id)
        &&& b.changes@ == a.changes@ + cs
        &&& cs.len() == record_count(s, es[i])
        &&& from_input(s, es[i], cs) == content(b.document, id)
    }),
{
    let a = xs[i];
    let b = xs[i+1];
    let e = es[i];
    let cs = b.changes@.skip(a.changes@.len() as int);
    assert(code_node(doc, id));
    crate::mixed::code_prefix::<H>(doc, start, xs, es, i, id);
    assert(Staged::apply::<H>.ensures((a, e), Ok(b)));
    if let Some((at, input)) = crate::typing::insertion(e) {
        assert(crate::mixed::typed(a.document, b.document, e, cs));
        assert(crate::typing::target(a.document, e, at) == Some(id));
        assert(code_node(b.document, id));
        assert(cs =~= crate::mixed::code_delta(e));
    } else {
        if i > 0 {
            assert(Staged::apply::<H>.ensures((xs[i-1], es[i-1]), Ok(a)));
        }
        replay_input::<H>(a, b, e, id);
    }
}

proof fn replay_block_other<H: crate::wrap::EditHandler>(
    doc: Document, start: Staged, xs: Seq<Staged>, es: Seq<Edit>, i: int, id: NodeId,
)
    requires code_batch(doc, es), origin(doc, start), code_node(doc, id), destination(es[i]) != Some(id),
        crate::stage::prefix(start, es, Staged::apply::<H>, xs), 0 <= i < xs.len()-1,
    ensures content(xs[i].document, id) == content(xs[i+1].document, id),
{
    let v = initial_texts(doc);
    assert(crate::mixed::seed(doc, es, v));
    exact_prefix::<H>(doc, start, xs, es, i, id, v);
    exact_prefix::<H>(doc, start, xs, es, i+1, id, v);
    let prior = code_history(v, es, i).0;
    assert(crate::mixed::code_splice(prior[id], id, es[i]) == prior[id]);
}

proof fn replay_block_wrap<H: crate::wrap::EditHandler>(
    doc: Document, start: Staged, xs: Seq<Staged>, es: Seq<Edit>, i: int,
)
    requires code_batch(doc, es), destination(es[i]).is_none(),
        crate::stage::prefix(start, es, Staged::apply::<H>, xs), 0 <= i < xs.len()-1,
    ensures xs[i+1].changes@ == xs[i].changes@,
{
    assert(crate::wrapping::only_wrap(es[i]));
    assert(Staged::apply::<H>.ensures((xs[i], es[i]), Ok(xs[i+1])));
}

proof fn replay_blocks<H: crate::wrap::EditHandler>(
    doc: Document, start: Staged, xs: Seq<Staged>, es: Seq<Edit>, n: int, tail: Seq<Change>,
)
    requires code_batch(doc, es), origin(doc, start),
        crate::stage::prefix(start, es, Staged::apply::<H>, xs), 0 <= n < xs.len(),
    ensures ({
        let result = read_blocks(initial_texts(doc), es, xs[n].changes@ + tail, n);
        &&& result.1 == xs[n].changes@.len()
        &&& forall|id: NodeId| #[trigger] code_node(doc, id) ==>
            result.0.contains_key(id) && result.0[id] == content(xs[n].document, id)
    }),
    decreases n,
{
    hide(record_count);
    hide(crate::stage::prefix);
    hide(code_batch);
    hide(destination);
    hide(origin);
    hide(initial_texts);
    hide(code_node);
    hide(content);
    hide(from_input);
    hide(crate::mixed::code_history);
    let v = initial_texts(doc);
    let stream = xs[n].changes@ + tail;
    if n == 0 {
        reveal(crate::stage::prefix);
        reveal(origin);
        reveal(initial_texts);
        reveal(code_node);
        reveal(content);
        assert forall|id: NodeId| #[trigger] code_node(doc, id) implies
            v.contains_key(id) && v[id] == content(start.document, id) by {
            assert(start.document.arena.nodes@.contains_key(id.0));
        }
    } else {
        let i = n-1;
        let a = xs[i];
        let b = xs[n];
        let e = es[i];
        let cs = b.changes@.skip(a.changes@.len() as int);
        if let Some(id) = destination(e) {
            replay_block_step::<H>(doc, start, xs, es, i, id);
        } else {
            replay_block_wrap::<H>(doc, start, xs, es, i);
            assert(cs =~= seq![]);
            assert(b.changes@ =~= a.changes@ + cs);
        }
        assert(stream =~= a.changes@ + (cs + tail));
        replay_blocks::<H>(doc, start, xs, es, i, cs + tail);
        let (prior, pos) = read_blocks(v, es, stream, i);
        assert(pos == a.changes@.len());
        assert(stream.subrange(pos, b.changes@.len() as int) =~= cs);
        let result = read_blocks(v, es, stream, n);
        if let Some(id) = destination(e) {
            assert(code_node(doc, id));
            assert(prior[id] == content(a.document, id));
            assert(result.0 == prior.insert(id, content(b.document, id)));
        }
        assert forall|id: NodeId| #[trigger] code_node(doc, id) implies
            result.0.contains_key(id) && result.0[id] == content(b.document, id) by {
            if destination(e) != Some(id) {
                replay_block_other::<H>(doc, start, xs, es, i, id);
            }
        }
    }
}
}

verus! {
proof fn replay_boundaries<H: crate::wrap::EditHandler>(
    doc: Document, start: Staged, xs: Seq<Staged>, es: Seq<Edit>, n: int,
)
    requires code_batch(doc, es), origin(doc, start),
        crate::stage::prefix(start, es, Staged::apply::<H>, xs), 0 <= n < xs.len(),
    ensures forall|i: int| 0 <= i <= n ==> {
        let stream = xs[n].changes@;
        let result = #[trigger] read_blocks(initial_texts(doc), es, xs[n].changes@, i);
        &&& 0 <= result.1 <= stream.len()
        &&& stream.take(result.1) == xs[i].changes@
        &&& forall|id: NodeId| #[trigger] code_node(doc, id) ==>
            result.0.contains_key(id) && result.0[id] == content(xs[i].document, id)
    },
    decreases n,
{
    hide(read_blocks);
    hide(code_batch);
    hide(origin);
    hide(content);
    hide(initial_texts);
    let stream = xs[n].changes@;
    if n > 0 {
        replay_boundaries::<H>(doc, start, xs, es, n-1);
        let a = xs[n-1];
        assert(!crate::mutation::node_edit(es[n-1])) by { reveal(code_batch); }
        assert(Staged::apply::<H>.ensures((a, es[n-1]), Ok(xs[n])));
        assert(a.changes@ == stream.take(a.changes@.len() as int)) by {
            assert(a.changes@ =~= stream.take(a.changes@.len() as int));
        }
    }
    assert forall|i: int| 0 <= i <= n implies ({
        let result = #[trigger] read_blocks(initial_texts(doc), es, stream, i);
        &&& 0 <= result.1 <= stream.len()
        &&& stream.take(result.1) == xs[i].changes@
        &&& forall|id: NodeId| #[trigger] code_node(doc, id) ==>
            result.0.contains_key(id) && result.0[id] == content(xs[i].document, id)
    }) by {
        let len = xs[i].changes@.len() as int;
        if i < n {
            let prev = xs[n-1].changes@;
            let old = read_blocks(initial_texts(doc), es, prev, i);
            assert(prev.take(old.1) == xs[i].changes@);
            assert(stream.take(len) =~= xs[i].changes@);
        } else {
            assert(stream.take(len) =~= stream);
        }
        let tail = stream.skip(len);
        assert(xs[i].changes@ + tail =~= stream);
        replay_blocks::<H>(doc, start, xs, es, i, tail);
    }
}
}

verus! {
#[verifier::opaque]
pub(crate) closed spec fn committed(a: Document, b: Document, es: Seq<Edit>, cs: Seq<Change>) -> bool {
    let result = read_blocks(initial_texts(a), es, cs, es.len() as int);
    &&& result.1 == cs.len()
    &&& forall|id: NodeId| #[trigger] code_node(a, id) ==>
        result.0.contains_key(id) && result.0[id] == content(b, id)
}

pub(crate) proof fn commit_staged<H: crate::wrap::EditHandler>(
    doc: Document, start: Staged, xs: Seq<Staged>, es: Seq<Edit>,
)
    requires code_batch(doc, es), origin(doc, start),
        crate::stage::prefix(start, es, Staged::apply::<H>, xs), xs.len() == es.len()+1,
    ensures committed(doc, xs.last().document, es, xs.last().changes@),
{
    reveal(committed);
    replay_blocks::<H>(doc, start, xs, es, es.len() as int, seq![]);
    assert(xs.last().changes@ + seq![] =~= xs.last().changes@);
}

pub(crate) proof fn commit_single(
    a: Document, copy: Document, b: Document, es: Seq<Edit>, cs: Seq<Change>,
)
    requires code_batch(a, es), crate::trace::single_replace(es),
        crate::wrap::sound(copy), crate::tree::same_nodes(a, copy),
        crate::trace::write_result(copy, b, es[0], Some(cs)),
    ensures committed(a, b, es, cs),
{
    reveal(committed);
    reveal_with_fuel(read_blocks, 2);
    reveal_with_fuel(crate::mixed::width_from, 2);
    let v = initial_texts(a);
    if let Edit::ReplaceNodeText { node, text } = es[0] {
        assert(code_node(a, node));
        assert(copy.arena.nodes@.contains_key(node.0));
        assert(v[node] == content(copy, node));
        code_write(copy, b, node, text, cs);
        replay_code_write(copy, b, node, text, cs);
        assert(cs.subrange(0, cs.len() as int) =~= cs);
        assert(record_count(v[node], es[0]) == cs.len());
        assert(from_input(v[node], es[0], cs) == text@);
        let result = read_blocks(v, es, cs, 1);
        assert(result.0 == v.insert(node, text@));
        assert forall|id: NodeId| #[trigger] code_node(a, id) implies
            result.0.contains_key(id) && result.0[id] == content(b, id) by {
            assert(copy.arena.nodes@.contains_key(id.0));
        }
    }
}
}

verus! {
// A committed wrap can allocate a quote, list or item, never a code block.
proof fn created_container(b: Document, edit: Edit, base: int, id: NodeId)
    requires crate::mixed::created(b, edit, base),
        base <= id.0 < base + crate::wrapping::cost(edit),
    ensures !code_node(b, id),
{
    match edit {
        Edit::WrapInQuote(_) => {},
        Edit::WrapInList { .. } => {},
        _ => { assert(false); },
    }
}

proof fn code_domain(a: Document, b: Document, es: Seq<Edit>, id: NodeId)
    requires crate::mixed::code_result(a, b, es),
        b.arena.next_id == a.arena.next_id + crate::wrapping::budget(es, es.len() as int),
    ensures code_node(a, id) == code_node(b, id),
{
    hide(crate::order::batch);
    hide(crate::mixed::parent_batch);
    hide(crate::mixed::batch_targets);
    hide(crate::mixed::created);
    hide(crate::mixed::same_shape);
    if a.arena.nodes@.contains_key(id.0) {
        assert(crate::mixed::kept(a, b, id.0));
    } else if code_node(b, id) {
        let j = crate::mixed::allocation_index(es, es.len() as int, id.0 - a.arena.next_id);
        let base = a.arena.next_id + crate::wrapping::budget(es, j);
        created_container(b, es[j], base, id);
    }
}

proof fn read_domain(a: Document, es: Seq<Edit>, cs: Seq<Change>, n: int, id: NodeId)
    requires code_batch(a, es), 0 <= n <= es.len(),
    ensures read_blocks(initial_texts(a), es, cs, n).0.contains_key(id) == code_node(a, id),
    decreases n,
{
    hide(from_input);
    hide(record_count);
    if n > 0 {
        read_domain(a, es, cs, n-1, id);
        if destination(es[n-1]) == Some(id) {
            assert(code_node(a, id));
        }
    }
}

pub(crate) proof fn committed_texts(a: Document, b: Document, es: Seq<Edit>, cs: Seq<Change>)
    requires committed(a, b, es, cs), code_batch(a, es), crate::mixed::code_result(a, b, es),
        b.arena.next_id == a.arena.next_id + crate::wrapping::budget(es, es.len() as int),
    ensures read_blocks(initial_texts(a), es, cs, es.len() as int)
        == (initial_texts(b), cs.len() as int),
{
    hide(read_blocks);
    hide(code_batch);
    hide(crate::mixed::code_result);
    reveal(committed);
    let output = read_blocks(initial_texts(a), es, cs, es.len() as int).0;
    assert forall|id: NodeId| #[trigger] output.contains_key(id)
        == initial_texts(b).contains_key(id) by {
        code_domain(a, b, es, id);
        read_domain(a, es, cs, es.len() as int, id);
    }
    assert forall|id: NodeId| #[trigger] output.contains_key(id) implies
        output[id] == initial_texts(b)[id] by {
        read_domain(a, es, cs, es.len() as int, id);
    }
    assert(output =~= initial_texts(b));
}
}

verus! {
// Reading a complete batch cannot depend on records from later batches.
pub(crate) proof fn read_with_tail(
    v: Texts, es: Seq<Edit>, cs: Seq<Change>, tail: Seq<Change>, n: int,
)
    requires 0 <= n <= es.len(), read_blocks(v, es, cs, n).1 <= cs.len(),
    ensures read_blocks(v, es, cs + tail, n) == read_blocks(v, es, cs, n),
        0 <= read_blocks(v, es, cs, n).1,
    decreases n,
{
    hide(record_count);
    hide(from_input);
    if n > 0 {
        let (prior, pos) = read_blocks(v, es, cs, n-1);
        read_with_tail(v, es, cs, tail, n-1);
        if let Some(id) = destination(es[n-1]) {
            let next = pos + record_count(prior[id], es[n-1]);
            assert((cs + tail).subrange(pos, next) =~= cs.subrange(pos, next));
        }
    }
}
}

verus! {
pub(crate) proof fn equal_code_text(a: Document, b: Document, id: NodeId)
    requires initial_texts(a) == initial_texts(b), code_node(a, id), code_node(b, id),
    ensures content(a, id) == content(b, id),
{
    assert(initial_texts(a)[id] == initial_texts(b)[id]);
}
}
