use crate::{
    TextBlockPosition,
    remap::{Change, admissible, affinity, prefix, step, valid},
    removals::{keep, retained},
    transactions::{end, left},
};
use vstd::prelude::*;

verus! {
pub(crate) open spec fn simple(cs: Seq<Change>) -> bool {
    forall|i: int| 0 <= i < cs.len() ==> match #[trigger] cs[i] {
        Change::Insert { .. } => true,
        Change::Delete { start, end, .. } => start <= end,
        _ => false,
    }
}

proof fn append(cs: Seq<Change>, c: Change, p: TextBlockPosition)
    requires admissible(cs, p), valid(end(cs, p), c),
    ensures admissible(cs.push(c), p), prefix(cs.push(c), p, cs.len() as int) == end(cs, p),
{
    let after = cs.push(c);
    assert(after =~= cs + seq![c]);
    left(cs, seq![c], p, cs.len() as int);
    assert forall|i: int| 0 <= i < after.len() implies
        #[trigger] valid(prefix(after, p, i), after[i]) by {
        if i < cs.len() {
            left(cs, seq![c], p, i);
            assert(valid(prefix(cs, p, i), cs[i]));
        }
    }
}

// Before the cutoff, all changes to this block survive. Beyond it, the
// filter can only retain changes to other blocks.
proof fn scan(
    starts: Map<u64, usize>, cs: Seq<Change>, p: TextBlockPosition, n: int, i: int,
)
    requires
        simple(cs), 0 <= n <= cs.len(), 0 <= i <= cs.len(),
        n == if starts.contains_key(p.block.0) { starts[p.block.0] as int } else { cs.len() as int },
        admissible(cs.take(n), p),
    ensures ({
        let out = retained(starts, cs, i);
        &&& admissible(out, p)
        &&& end(out, p) == prefix(cs.take(n), p, if i <= n { i } else { n })
        &&& end(out, p).block == p.block
    }),
    decreases i,
{
    if i > 0 {
        let j = i - 1;
        scan(starts, cs, p, n, j);
        let prior = retained(starts, cs, j);
        let q = end(prior, p);
        let c = cs[j];
        let out = retained(starts, cs, i);
        if j < n {
            assert(cs.take(n)[j] == c);
            assert(valid(prefix(cs.take(n), p, j), cs.take(n)[j]));
        }
        if keep(starts, c, j) != (j < n) {
            assert(step(q, c) == (q.block, q.offset as int));
            assert(affinity(q, c) == q.affinity);
        }
        if keep(starts, c, j) {
            append(prior, c, p);
            assert(prefix(out, p, out.len() - 1) == q);
        }
    }
}

pub(crate) proof fn filter(
    starts: Map<u64, usize>, cs: Seq<Change>, p: TextBlockPosition, n: int,
)
    requires
        simple(cs), 0 <= n <= cs.len(),
        n == if starts.contains_key(p.block.0) { starts[p.block.0] as int } else { cs.len() as int },
        admissible(cs.take(n), p),
    ensures ({
        let out = retained(starts, cs, cs.len() as int);
        &&& admissible(out, p)
        &&& end(out, p) == end(cs.take(n), p)
    }),
{
    scan(starts, cs, p, n, cs.len() as int);
}
}
