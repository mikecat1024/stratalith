use crate::attachment::{attached, forest};
use crate::element::{ElementId, OperationId};
use crate::registration::piece;
use crate::reindex::rendered;
use crate::run_map::Runs;
use crate::tail_record::{Order, recorded};
use crate::tail_walk::parent;
use crate::visible::{begin, length};
use vstd::prelude::*;

verus! {
proof fn prefix(a: Runs, b: Runs, before: Order, after: Order, n: int)
    requires 0 <= n <= before.len() <= after.len(), after.take(before.len() as int) == before,
        forall|i: int| 0 <= i < before.len() ==>
            a[(#[trigger] before[i]).0].text@ == b[before[i].0].text@,
    ensures rendered(b, after, n) == rendered(a, before, n),
    decreases n,
{
    if n > 0 {
        prefix(a, b, before, after, n - 1);
        assert(after[n - 1] == before[n - 1]);
        if n > 1 { assert(after[n - 2] == before[n - 2]); }
        assert(begin(after, n - 1) == begin(before, n - 1));
    }
}

// Each complete chunk contributes 1024 scalars. The last may be shorter.
proof fn suffix(
    b: Runs, before: Order, after: Order, op: OperationId, time: u64, text: Seq<char>,
    shown: bool, n: int,
)
    requires before.len() <= n <= after.len(),
        recorded(before, after, op, Some(shown), text.len() as int, text.len() as int),
        forall|i: int| before.len() <= i < after.len() ==>
            piece((#[trigger] after[i]).0, b[after[i].0], text, time),
    ensures ({
        let end = if n < after.len() { (n - before.len()) * 1024 } else { text.len() as int };
        rendered(b, after, n) == rendered(b, after, before.len() as int)
            + if shown { text.take(end) } else { seq![] }
    }),
    decreases n - before.len(),
{
    let prior = rendered(b, after, before.len() as int);
    if n == before.len() {
        assert(text.take(0) =~= seq![]);
        assert(prior + seq![] =~= prior);
        return;
    }
    let i = n - 1;
    suffix(b, before, after, op, time, text, shown, i);
    let k = after[i].0;
    let start = (i - before.len()) * 1024;
    let end = if n < after.len() { start + 1024 } else { text.len() as int };
    assert(piece(k, b[k], text, time));
    assert(k.character == start);
    if i == before.len() {
        if i > 0 { assert(after[i - 1] == before.last()); }
    } else {
        assert(after[i - 1].1 == length(before) + if shown { start } else { 0int });
    }
    assert(begin(after, i) == length(before) + if shown { start } else { 0int });
    assert(after[i].1 == length(before) + if shown { end } else { 0int });
    if shown {
        assert(start < end <= text.len());
        assert(k.character + b[k].len == end);
        assert(b[k].text@ == text.subrange(start, end));
        assert(text.take(start) + b[k].text@ =~= text.take(end));
        assert(rendered(b, after, n) =~= prior + text.take(end));
    }
}

pub(crate) proof fn extend(
    a: Runs, roots: Seq<ElementId>, b: Runs, out: Seq<ElementId>,
    first: ElementId, time: u64, text: Seq<char>, before: Order, after: Order, shown: bool,
)
    requires forest(a, roots), forest(b, out),
        attached(a, roots, b, out, parent(a, roots), first, time, text, 0),
        recorded(before, after, first.insertion, Some(shown), text.len() as int, text.len() as int),
        forall|i: int| 0 <= i < before.len() ==> a.contains_key((#[trigger] before[i]).0),
        forall|i: int| 0 <= i < after.len() ==> b.contains_key((#[trigger] after[i]).0),
    ensures rendered(b, after, after.len() as int) ==
        rendered(a, before, before.len() as int) + if shown { text } else { seq![] },
{
    assert forall|i: int| 0 <= i < before.len() implies
        a[(#[trigger] before[i]).0].text@ == b[before[i].0].text@ by {
        assert(a.contains_key(before[i].0));
    }
    prefix(a, b, before, after, before.len() as int);
    assert forall|i: int| before.len() <= i < after.len() implies
        piece((#[trigger] after[i]).0, b[after[i].0], text, time) by {
        assert(after[i].0.insertion == first.insertion);
        assert(b.contains_key(after[i].0));
    }
    suffix(b, before, after, first.insertion, time, text, shown, after.len() as int);
    assert(text.take(text.len() as int) =~= text);
}
}
