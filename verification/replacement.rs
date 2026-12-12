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
