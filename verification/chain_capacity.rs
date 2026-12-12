use crate::attachment::{attached, forest};
use crate::element::ElementId;
use crate::registration::{covered, piece};
use crate::replica_capacity::{bound, cardinality, within_limit};
use crate::replica_population::{self, population};
use crate::replica_walk::{complete, keys};
use crate::run_map::{Runs, owner};
use crate::scalar_order::{chunk, flatten, full, same};
use crate::tail_walk::parent;
use crate::undo_update::Groups;
use vstd::prelude::*;

verus! {
type Ids = Seq<ElementId>;

proof fn include(m: Runs, all: Ids, i: int, id: ElementId)
    requires 0 <= i < all.len(), owner(m, all[i], id),
    ensures flatten(m, all).contains(id),
    decreases all.len(),
{
    let prior = flatten(m, all.drop_last());
    if i == all.len() - 1 {
        let k = all[i];
        let j = id.character - k.character;
        assert(chunk(k, m[k].len)[j] == id);
        assert(flatten(m, all)[prior.len() + j] == id);
    } else {
        assert(all.drop_last()[i] == all[i]);
        include(m, all.drop_last(), i, id);
        assert(flatten(m, all)[prior.index_of(id)] == id);
    }
}

// Every stored ID occurs in the traversal, including hidden runs.
proof fn covers(m: Runs, roots: Ids)
    requires forest(m, roots),
    ensures full(m, roots).to_set().len() <= full(m, roots).len(),
        forall|id: ElementId| #[trigger] covered(m, id) ==> full(m, roots).to_set().contains(id),
{
    complete(m, roots);
    let all = keys(m, roots);
    cardinality(full(m, roots));
    assert forall|id: ElementId| #[trigger] covered(m, id) implies full(m, roots).to_set().contains(id) by {
        let k = choose|k: ElementId| #[trigger] owner(m, k, id);
        assert(all.to_set().contains(k));
        assert(all.contains(k));
        include(m, all, all.index_of(k), id);
    }
}

pub(crate) proof fn representable(m: Runs, roots: Ids)
    requires forest(m, roots), full(m, roots).len() <= usize::MAX,
    ensures within_limit(m),
{
    covers(m, roots);
    assert(bound(m, full(m, roots).to_set()));
}

pub(crate) proof fn length(m: Runs, roots: Ids, groups: &Groups)
    requires forest(m, roots),
    ensures replica_population::length(m, roots, groups) <= full(m, roots).len(),
{
    covers(m, roots);
    replica_population::size(m, roots, groups);
    let ids = full(m, roots).to_set();
    assert forall|id: ElementId| #[trigger] population(m, groups).contains(id) implies ids.contains(id) by {
        let k = choose|k: ElementId| #[trigger] owner(m, k, id) && crate::reindex::current(m, groups)(k);
        assert(covered(m, id));
    }
    vstd::set_lib::lemma_len_subset(population(m, groups), ids);
}

// The first new key starts at zero. Each subsequent one starts exactly
// where its predecessor ends, including the final, possibly short run.
proof fn suffix(m: Runs, all: Ids, start: int, n: int)
    requires
        0 <= start < n <= all.len(),
        forall|i: int| start <= i < all.len() ==> {
            let k = #[trigger] all[i];
            &&& m.contains_key(k)
            &&& k.character == (i - start) * 1024
            &&& i + 1 < all.len() ==> m[k].len == 1024
        },
    ensures ({
        let k = all[n-1];
        flatten(m, all.take(n)).len() == flatten(m, all.take(start)).len() + k.character + m[k].len
    }),
    decreases n - start,
{
    assert(all.take(n).last() == all[n-1]);
    assert(all.take(n).drop_last() =~= all.take(n-1));
    assert(all[n-1].character == (n-1-start) * 1024);
    if start < n - 1 {
        suffix(m, all, start, n-1);
        assert(m[all[n-2]].len == 1024);
    }
}

pub(crate) proof fn extension(
    a: Runs, roots: Ids, b: Runs, out: Ids, first: ElementId, time: u64, s: Seq<char>,
)
    requires forest(a, roots), forest(b, out),
        attached(a, roots, b, out, parent(a, roots), first, time, s, 0),
        s.len() <= u32::MAX as int + 1,
    ensures full(b, out).len() == full(a, roots).len() + s.len(),
{
    let prior = keys(a, roots);
    let all = keys(b, out);
    let start = prior.len() as int;
    complete(a, roots);
    crate::tail_walk::prefix(a, roots, b, out, first, time, s);
    crate::tail_chain::suffix(b, out, start, first, time, s);
    assert forall|i: int| 0 <= i < prior.len() implies a[#[trigger] prior[i]].len == b[prior[i]].len by {
        assert(prior.to_set().contains(prior[i]));
        assert(a.contains_key(prior[i]));
    }
    same(a, b, prior);
    assert forall|i: int| start <= i < all.len() implies {
        let k = #[trigger] all[i];
        &&& b.contains_key(k)
        &&& k.character == (i - start) * 1024
        &&& i + 1 < all.len() ==> b[k].len == 1024
    } by {
        assert(piece(all[i], b[all[i]], s, time));
    }
    suffix(b, all, start, all.len() as int);
    assert(all.take(all.len() as int) =~= all);
}
}
