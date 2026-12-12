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
