use crate::attachment::forest;
use crate::element::ElementId;
use crate::registration::piece;
use crate::replica_walk::{advance, finish, keys, state, step};
use crate::run_map::Runs;
use vstd::prelude::*;

verus! {
proof fn chain(
    b: Runs, out: Seq<ElementId>, n: int, k: ElementId, time: u64, text: Seq<char>,
)
    requires forest(b, out), state(b, out, n, seq![k]),
        forall|q: ElementId| #[trigger] b.contains_key(q) && q.insertion == k.insertion
            ==> piece(q, b[q], text, time),
    ensures keys(b, out).len() > n,
        forall|i: int| n <= i < keys(b, out).len() ==> {
            let id = #[trigger] keys(b, out)[i];
            &&& b.contains_key(id)
            &&& id.insertion == k.insertion
            &&& id.character == k.character + (i - n) * 1024
            &&& (i + 1 == keys(b, out).len()) == (id.character + b[id].len == text.len())
        },
    decreases b.dom().len() - n,
{
    step(b, out, n, seq![k]);
    assert(piece(k, b[k], text, time));
    assert(advance(b, seq![k]) =~= b[k].children@);
    if k.character + b[k].len == text.len() {
        assert(b[k].children@ =~= seq![]);
        finish(b, out, n + 1);
    } else {
        let next = b[k].children@[0];
        assert(b[k].children@ =~= seq![next]);
        chain(b, out, n + 1, next, time, text);
    }
}

pub(crate) proof fn suffix(
    b: Runs, out: Seq<ElementId>, n: int, first: ElementId, time: u64, text: Seq<char>,
)
    requires forest(b, out), state(b, out, n, seq![first]), first.character == 0, text.len() > 0,
        forall|k: ElementId| #[trigger] b.contains_key(k) && k.insertion == first.insertion
            ==> piece(k, b[k], text, time),
    ensures keys(b, out).len() > n,
        keys(b, out).last().character + b[keys(b, out).last()].len == text.len(),
        forall|i: int| n <= i < keys(b, out).len() ==> {
            let id = #[trigger] keys(b, out)[i];
            &&& b.contains_key(id)
            &&& id.insertion == first.insertion
            &&& id.character == (i - n) * 1024
            &&& (i + 1 == keys(b, out).len()) == (id.character + b[id].len == text.len())
        },
{
    chain(b, out, n, first, time, text);
}
}
