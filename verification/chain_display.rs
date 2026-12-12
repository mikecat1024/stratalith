use crate::attachment::{attached, forest};
use crate::element::{ElementId, OperationId};
use crate::registration::piece;
use crate::replica_walk::{complete, keys};
use crate::run_map::Runs;
use crate::tail_walk::parent;
use crate::undo_agreement::hidden;
use crate::undo_history::Records;
use crate::undo_output::{display, shown};
use vstd::prelude::*;

verus! {
pub(crate) open spec fn render(m: Runs, roots: Seq<ElementId>, xs: Records) -> Seq<char> {
    let all = keys(m, roots);
    display(m, all, xs, all.len() as int)
}

proof fn prefix(
    a: Runs, before: Seq<ElementId>, b: Runs, after: Seq<ElementId>, xs: Records, n: int,
)
    requires
        0 <= n <= before.len() <= after.len(), after.take(before.len() as int) == before,
        forall|i: int| 0 <= i < before.len() ==> {
            let k = #[trigger] before[i];
            &&& a[k].text@ == b[k].text@
            &&& shown(xs, a[k]) == shown(xs, b[k])
        },
    ensures display(a, before, xs, n) == display(b, after, xs, n),
    decreases n,
{
    if n > 0 {
        prefix(a, before, b, after, xs, n - 1);
        assert(before[n - 1] == after[n - 1]);
    }
}

proof fn suffix(
    b: Runs, all: Seq<ElementId>, start: int, op: OperationId, time: u64, s: Seq<char>,
    xs: Records, n: int,
)
    requires
        0 <= start < all.len(), start <= n <= all.len(),
        forall|i: int| start <= i < all.len() ==> {
            let k = #[trigger] all[i];
            &&& k.insertion == op && k.character == (i - start) * 1024
            &&& piece(k, b[k], s, time)
            &&& (i + 1 == all.len()) == (k.character + b[k].len == s.len())
        },
    ensures ({
        let end = if n < all.len() { (n - start) * 1024 } else { s.len() as int };
        display(b, all, xs, n) == display(b, all, xs, start)
            + if hidden(xs, op) { seq![] } else { s.take(end) }
    }),
    decreases n - start,
{
    let prior = display(b, all, xs, start);
    if n == start {
        assert(s.take(0) =~= seq![]);
        assert(prior + seq![] =~= prior);
        return;
    }
    suffix(b, all, start, op, time, s, xs, n - 1);
    let k = all[n - 1];
    let offset = (n - 1 - start) * 1024;
    let end = if n < all.len() { offset + 1024 } else { s.len() as int };
    assert(piece(k, b[k], s, time));
    assert(shown(xs, b[k]) == !hidden(xs, op));
    if !hidden(xs, op) {
        assert(k.character + b[k].len == end);
        assert(b[k].text@ == s.subrange(offset, end));
        assert(s.take(offset) + b[k].text@ =~= s.take(end));
        assert(display(b, all, xs, n) =~= prior + s.take(end));
    }
}

pub(crate) proof fn extension(
    a: Runs, roots: Seq<ElementId>, b: Runs, out: Seq<ElementId>, first: ElementId,
    time: u64, s: Seq<char>, xs: Records,
)
    requires forest(a, roots), forest(b, out),
        attached(a, roots, b, out, parent(a, roots), first, time, s, 0),
        s.len() <= u32::MAX as int + 1,
    ensures render(b, out, xs) == render(a, roots, xs)
        + if hidden(xs, first.insertion) { seq![] } else { s },
{
    let before = keys(a, roots);
    let after = keys(b, out);
    let n = before.len() as int;
    complete(a, roots);
    crate::tail_walk::prefix(a, roots, b, out, first, time, s);
    crate::tail_chain::suffix(b, out, n, first, time, s);
    assert forall|i: int| 0 <= i < before.len() implies {
        let k = #[trigger] before[i];
        &&& a[k].text@ == b[k].text@
        &&& shown(xs, a[k]) == shown(xs, b[k])
    } by {
        assert(before.to_set().contains(before[i]));
        assert(a.contains_key(before[i]));
    }
    prefix(a, before, b, after, xs, n);
    suffix(b, after, n, first.insertion, time, s, xs, after.len() as int);
    assert(s.take(s.len() as int) =~= s);
}
}
