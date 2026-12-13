use crate::{OperationId, replay_layout::scan::sorted, undo_order::{later, pair}};
use vstd::prelude::*;

verus! {
type Stamp = (u64, OperationId);

proof fn distinct(index: Set<Stamp>, rows: Seq<Stamp>)
    requires sorted(index, rows),
    ensures rows.no_duplicates(), rows.len() == index.len(),
{
    assert forall|i: int, j: int| 0 <= i < j < rows.len() implies
        #[trigger] rows[i] != #[trigger] rows[j] by {
        assert(later(rows[j], rows[i]));
        pair(rows[i], rows[i]);
    }
    rows.unique_seq_to_set();
}

// At the first disagreement each stamp would have to occur later in the
// other scan, forcing both stamps to be strictly later than each other.
proof fn agree(index: Set<Stamp>, a: Seq<Stamp>, b: Seq<Stamp>, n: int)
    requires sorted(index, a), sorted(index, b), a.no_duplicates(), b.no_duplicates(),
        0 <= n <= a.len(), n <= b.len(),
    ensures forall|i: int| 0 <= i < n ==> #[trigger] a[i] == b[i],
    decreases n,
{
    if n == 0 { return; }
    let i = n-1;
    agree(index, a, b, i);
    if a[i] != b[i] {
        a.to_set_ensures();
        b.to_set_ensures();
        assert(a.contains(a[i]) && b.contains(b[i]));
        assert(a.to_set().contains(a[i]) && b.to_set().contains(b[i]));
        assert(b.to_set().contains(a[i]) && a.to_set().contains(b[i]));
        assert(b.contains(a[i]) && a.contains(b[i]));
        let j = a.index_of(b[i]);
        let k = b.index_of(a[i]);
        assert(a[j] == b[i] && b[k] == a[i]);
        if j < i { assert(a[j] == b[j]); }
        if k < i { assert(a[k] == b[k]); }
        assert(i < j && i < k);
        assert(later(a[j], a[i]) && later(b[k], b[i]));
        pair(a[i], b[i]);
    }
}

pub(crate) proof fn unique(index: Set<Stamp>, a: Seq<Stamp>, b: Seq<Stamp>)
    requires sorted(index, a), sorted(index, b),
    ensures a == b,
{
    distinct(index, a);
    distinct(index, b);
    agree(index, a, b, a.len() as int);
    assert(a =~= b);
}

pub(crate) open spec fn stamps(index: Set<Stamp>) -> Seq<Stamp> {
    choose|rows: Seq<Stamp>| sorted(index, rows)
}

pub(crate) proof fn canonical(index: Set<Stamp>, rows: Seq<Stamp>)
    requires sorted(index, rows),
    ensures stamps(index) == rows,
{
    assert(exists|xs: Seq<Stamp>| sorted(index, xs));
    unique(index, stamps(index), rows);
}
}
