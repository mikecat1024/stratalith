// The input is the sequence visited by UnionString::index, with the
// visibility decision for each run. Its order is independent of lookup.
use crate::visible::{append, length, locate, sorted};
use vstd::prelude::*;

verus! {
type Runs<K> = Seq<(K, usize, bool)>;

spec fn count<K>(runs: Runs<K>, n: int) -> nat
    decreases n,
{
    if n <= 0 { 0 } else {
        let (_, len, shown) = runs[n-1];
        count(runs, n-1) + if shown { len as nat } else { 0nat }
    }
}

proof fn monotone<K>(runs: Runs<K>, i: int, n: int)
    requires 0 <= i <= n <= runs.len(),
    ensures count(runs, i) <= count(runs, n),
    decreases n - i,
{
    if i < n { monotone(runs, i, n-1); }
}

fn build<K: Copy>(runs: &[(K, usize, bool)]) -> (order: Vec<(K, usize)>)
    requires count(runs@, runs.len() as int) <= usize::MAX,
    ensures sorted(order@), order.len() == runs.len(),
        length(order@) == count(runs@, runs.len() as int),
        forall|j: int| 0 <= j < runs.len() ==> (#[trigger] order@[j]).0 == runs@[j].0
            && order@[j].1 == count(runs@, j+1),
{
    let mut order = Vec::new();
    let mut i = 0;
    while i < runs.len()
        invariant
            count(runs@, runs.len() as int) <= usize::MAX,
            order.len() == i <= runs.len(), sorted(order@),
            length(order@) == count(runs@, i as int),
            forall|j: int| 0 <= j < i ==> (#[trigger] order@[j]).0 == runs@[j].0
                && order@[j].1 == count(runs@, j+1),
        decreases runs.len() - i,
    {
        let (key, len, shown) = runs[i];
        proof { monotone(runs@, i+1, runs.len() as int); }
        append(&mut order, key, len, shown);
        i += 1;
    }
    order
}

fn lookup<K: Copy>(runs: &[(K, usize, bool)], offset: usize) -> (r: Option<(usize, usize)>)
    requires count(runs@, runs.len() as int) <= usize::MAX,
    ensures r.is_some() == (offset < count(runs@, runs.len() as int)),
        r.is_some() ==> ({
            let (i, local) = r.unwrap();
            &&& i < runs.len() && runs@[i as int].2
            &&& local < runs@[i as int].1
            &&& count(runs@, i as int) + local == offset
        }),
{
    let order = build(runs);
    let (i, start) = locate(&order, offset)?;
    proof {
        assert(order@[i as int].1 == count(runs@, i+1));
        assert(start == count(runs@, i as int));
    }
    Some((i, offset - start))
}
}
