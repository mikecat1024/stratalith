use crate::element::ElementId;
use crate::replica_walk::keys;
use crate::run_map::Runs;
use vstd::prelude::*;

verus! {
pub(crate) open spec fn chunk(k: ElementId, len: usize) -> Seq<ElementId> {
    Seq::new(len as nat, |i: int| ElementId { insertion: k.insertion, character: (k.character+i) as u32 })
}

pub(crate) open spec fn flatten(m: Runs, all: Seq<ElementId>) -> Seq<ElementId>
    decreases all.len(),
{
    if all.len() == 0 { seq![] }
    else { flatten(m, all.drop_last()) + chunk(all.last(), m[all.last()].len) }
}

pub(crate) open spec fn full(m: Runs, roots: Seq<ElementId>) -> Seq<ElementId> {
    flatten(m, keys(m, roots))
}

pub(crate) proof fn same(a: Runs, b: Runs, all: Seq<ElementId>)
    requires forall|i: int| 0 <= i < all.len() ==> a[#[trigger] all[i]].len == b[all[i]].len,
    ensures flatten(a, all) == flatten(b, all),
    decreases all.len(),
{
    if all.len() > 0 {
        assert forall|i: int| 0 <= i < all.drop_last().len() implies
            a[#[trigger] all.drop_last()[i]].len == b[all.drop_last()[i]].len by {
            assert(all.drop_last()[i] == all[i]);
        }
        same(a, b, all.drop_last());
    }
}
}
