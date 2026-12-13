use crate::element::{ElementId, OperationId};
use crate::visible::{length, sorted};
use vstd::prelude::*;

verus! {
pub(crate) type Order = Seq<(ElementId, usize)>;

pub(crate) open spec fn room(before: Order, visibility: Option<bool>, total: int) -> bool {
    visibility.is_some() ==> sorted(before) && (visibility.unwrap() ==> length(before) + total <= usize::MAX)
}

// A prefix can end with a short chunk only when the input is exhausted.
pub(crate) open spec fn recorded(
    before: Order, after: Order, op: OperationId, visibility: Option<bool>, n: int, total: int,
) -> bool {
    if let Some(shown) = visibility {
        let added = after.len() - before.len();
        &&& sorted(after)
        &&& 0 <= n <= total
        &&& 0 <= added
        &&& (added - 1) * 1024 < n <= added * 1024
        &&& n < total ==> n == added * 1024
        &&& after.take(before.len() as int) == before
        &&& length(after) == length(before) + if shown { n } else { 0int }
        &&& forall|i: int| before.len() <= i < after.len() ==> {
            let offset = (i - before.len()) * 1024;
            let end = if i+1 < after.len() { offset + 1024 } else { n };
            &&& (#[trigger] after[i]).0.insertion == op
            &&& after[i].0.character == offset
            &&& after[i].1 == length(before) + if shown { end } else { 0int }
        }
    } else { after == before }
}

pub(crate) proof fn start(before: Order, op: OperationId, visibility: Option<bool>, total: int)
    requires total >= 0, room(before, visibility, total),
    ensures recorded(before, before, op, visibility, 0, total),
{
    assert(before.take(before.len() as int) =~= before);
}

pub(crate) proof fn append(
    before: Order, order: Order, next: Order, key: ElementId, shown: bool, n: int, len: usize, total: int,
)
    requires recorded(before, order, key.insertion, Some(shown), n, total),
        key.character == n, 0 < len <= 1024, n+len <= total,
        n+len < total ==> len == 1024, sorted(next),
        next == order.push((key, length(next))),
        length(next) == length(order) + if shown { len as int } else { 0int },
    ensures recorded(before, next, key.insertion, Some(shown), n+len, total),
{
    assert(next.take(before.len() as int) =~= order.take(before.len() as int));
    assert forall|i: int| before.len() <= i < next.len() implies {
        let offset = (i - before.len()) * 1024;
        let end = if i+1 < next.len() { offset + 1024 } else { n + len };
        &&& (#[trigger] next[i]).0.insertion == key.insertion
        &&& next[i].0.character == offset
        &&& next[i].1 == length(before) + if shown { end } else { 0int }
    } by {
        if i < order.len() { assert(next[i] == order[i]); }
    }
}
}
