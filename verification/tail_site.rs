use crate::attachment::{attached, forest, site};
use crate::element::ElementId;
use crate::registration::piece;
use crate::replica_walk::{keys, state};
use crate::run_map::{Runs, owner};
use crate::tail_chain::suffix;
use crate::tail_walk::{parent, prefix};
use vstd::prelude::*;

verus! {
proof fn terminal(
    b: Runs, out: Seq<ElementId>, n: int, first: ElementId, time: u64, s: Seq<char>,
)
    requires forest(b, out), state(b, out, n, seq![first]),
        first.character == 0, 0 < s.len() <= u32::MAX as int + 1,
        forall|k: ElementId| #[trigger] b.contains_key(k) && k.insertion == first.insertion
            ==> piece(k, b[k], s, time),
    ensures site(b, Some(ElementId {
        insertion: first.insertion, character: (s.len() - 1) as u32,
    }), parent(b, out)),
{
    suffix(b, out, n, first, time, s);
    let all = keys(b, out);
    assert(0 <= n <= all.len() - 1);
    let k = all[all.len() - 1];
    assert(b.contains_key(k) && k.insertion == first.insertion);
    assert(piece(k, b[k], s, time));
    assert(k.character + b[k].len == s.len());
    let id = ElementId { insertion: first.insertion, character: (s.len() - 1) as u32 };
    assert(id.character + 1 == s.len());
    assert(owner(b, k, id));
    assert(parent(b, out) == Some(k));
}

pub(crate) proof fn last(
    a: Runs, roots: Seq<ElementId>, b: Runs, out: Seq<ElementId>,
    first: ElementId, time: u64, s: Seq<char>,
)
    requires forest(a, roots), forest(b, out),
        attached(a, roots, b, out, parent(a, roots), first, time, s, 0),
        s.len() <= u32::MAX as int + 1,
    ensures site(b, Some(ElementId {
        insertion: first.insertion, character: (s.len() - 1) as u32,
    }), parent(b, out)),
{
    prefix(a, roots, b, out, first, time, s);
    terminal(b, out, keys(a, roots).len() as int, first, time, s);
}
}
