use crate::attachment::{attached, forest};
use crate::element::{ElementId, OperationId};
use crate::registration::piece;
use crate::reindex::{current, representable};
use crate::replica_offsets::correct;
use crate::replica_walk::{complete, keys};
use crate::run_map::Runs;
use crate::scalar_text::text;
use crate::tail_record::{Order, recorded};
use crate::tail_rows::{assemble, row};
use crate::tail_walk::parent;
use crate::undo::UndoneGroups;
use crate::visible::{begin, length};
use vstd::prelude::*;

verus! {
type Groups = UndoneGroups<OperationId, (u64, OperationId)>;

pub(crate) open spec fn cached(m: Runs, roots: Seq<ElementId>, groups: &Groups, order: Order) -> bool {
    let all = keys(m, roots);
    order.len() == all.len() && correct(m, all, current(m, groups), order)
}

pub(crate) proof fn entries(m: Runs, roots: Seq<ElementId>, groups: &Groups, order: Order)
    requires forest(m, roots), cached(m, roots, groups, order),
    ensures representable(m, roots, groups),
        forall|i: int| 0 <= i < order.len() ==> m.contains_key((#[trigger] order[i]).0),
{
    complete(m, roots);
    assert forall|i: int| 0 <= i < order.len() implies m.contains_key((#[trigger] order[i]).0) by {
        assert(order[i].0 == keys(m, roots)[i]);
        assert(keys(m, roots).to_set().contains(order[i].0));
    }
}

proof fn old_rows(
    a: Runs, roots: Seq<ElementId>, b: Runs, out: Seq<ElementId>,
    first: ElementId, time: u64, s: Seq<char>, before: Order, after: Order, groups: &Groups,
)
    requires forest(a, roots), cached(a, roots, groups, before),
        attached(a, roots, b, out, parent(a, roots), first, time, s, 0),
        before.len() <= after.len(), after.take(before.len() as int) == before,
        before.len() <= keys(b, out).len(), keys(b, out).take(before.len() as int) == keys(a, roots),
    ensures forall|i: int| 0 <= i < before.len() ==>
        (#[trigger] after[i]).0 == keys(b, out)[i] && row(b, after, current(b, groups), i),
{
    entries(a, roots, groups, before);
    let all = keys(a, roots);
    let show = current(a, groups);
    assert forall|i: int| 0 <= i < before.len() implies
        (#[trigger] after[i]).0 == keys(b, out)[i] && row(b, after, current(b, groups), i) by {
        let k = before[i].0;
        assert(after[i] == before[i]);
        assert(k == all[i] && k == keys(b, out)[i]);
        assert(a.contains_key(k));
        crate::tail_rows::extract(a, all, before, show, i);
        assert(b[k].deletions@ == a[k].deletions@);
        assert(current(b, groups)(k) == show(k));
        if i > 0 {
            assert(after[i - 1] == before[i - 1]);
        }
        assert(begin(after, i) == begin(before, i));
    }
}

// The final piece determines the number of chunks independently of visibility.
proof fn new_rows(
    b: Runs, out: Seq<ElementId>, first: ElementId, time: u64, s: Seq<char>,
    before: Order, after: Order, groups: &Groups,
)
    requires forest(b, out), first.character == 0, s.len() > 0,
        crate::replica_walk::state(b, out, before.len() as int, seq![first]),
        forall|k: ElementId| #[trigger] b.contains_key(k) && k.insertion == first.insertion
            ==> piece(k, b[k], s, time),
        recorded(before, after, first.insertion, Some(!groups.inactive(first.insertion)),
            s.len() as int, s.len() as int),
    ensures after.len() == keys(b, out).len(),
        forall|i: int| before.len() <= i < after.len() ==>
            (#[trigger] after[i]).0 == keys(b, out)[i] && row(b, after, current(b, groups), i),
{
    let all = keys(b, out);
    let n = before.len() as int;
    let shown = !groups.inactive(first.insertion);
    crate::tail_chain::suffix(b, out, n, first, time, s);
    let last = all[all.len() - 1];
    assert(last.character == (all.len() - 1 - n) * 1024);
    assert(piece(last, b[last], s, time));
    assert(after.len() == all.len());
    assert forall|i: int| before.len() <= i < after.len() implies
        (#[trigger] after[i]).0 == all[i] && row(b, after, current(b, groups), i) by {
        let k = all[i];
        let offset = (i - n) * 1024;
        assert(k.character == offset);
        assert(after[i].0 == k);
        assert(piece(k, b[k], s, time));
        assert(current(b, groups)(k) == shown);
        if i == n {
            if i > 0 { assert(after[i - 1] == before.last()); }
        } else {
            assert(after[i - 1].1 == length(before) + if shown { offset } else { 0int });
        }
        assert(begin(after, i) == length(before) + if shown { offset } else { 0int });
        assert(k.character + b[k].len == if i + 1 < all.len() { offset + 1024 } else { s.len() as int });
    }
}

pub(crate) proof fn extend(
    a: Runs, roots: Seq<ElementId>, b: Runs, out: Seq<ElementId>,
    first: ElementId, time: u64, s: Seq<char>, before: Order, after: Order, groups: &Groups,
)
    requires forest(a, roots), forest(b, out), cached(a, roots, groups, before),
        attached(a, roots, b, out, parent(a, roots), first, time, s, 0),
        recorded(before, after, first.insertion, Some(!groups.inactive(first.insertion)),
            s.len() as int, s.len() as int),
    ensures cached(b, out, groups, after),
        text(b, out, groups) == text(a, roots, groups) + if groups.inactive(first.insertion) { seq![] } else { s },
{
    crate::tail_walk::prefix(a, roots, b, out, first, time, s);
    old_rows(a, roots, b, out, first, time, s, before, after, groups);
    new_rows(b, out, first, time, s, before, after, groups);
    assemble(b, keys(b, out), after, current(b, groups));
    entries(a, roots, groups, before);
    entries(b, out, groups, after);
    crate::tail_render::extend(a, roots, b, out, first, time, s, before, after, !groups.inactive(first.insertion));
    crate::scalar_render::exact(a, roots, groups, before);
    crate::scalar_render::exact(b, out, groups, after);
}
}
