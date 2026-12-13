use crate::attachment::{attached, forest, ids};
use crate::element::{ElementId, OperationId};
use crate::registration::{complete, covered, piece};
use crate::reindex::current;
use crate::replica_capacity::within_limit;
use crate::replica_population::{population, size};
use crate::replica_walk::{self, keys};
use crate::run_map::{owner, Runs};
use crate::scalar_index::visible;
use crate::scalar_order::{chunk, flatten, full};
use crate::scalar_text;
use crate::undo_update::Groups;
use vstd::prelude::*;

verus! {
pub(crate) open spec fn chain(
    m: Runs, all: Seq<ElementId>, id: OperationId, stamp: u64, text: Seq<char>,
) -> bool {
    &&& all.len() > 0
    &&& forall|i: int| 0 <= i < all.len() ==> {
        let k = #[trigger] all[i];
        &&& m.contains_key(k) && k.insertion == id && k.character == i * 1024
        &&& piece(k, m[k], text, stamp)
        &&& (i + 1 == all.len()) == (k.character + m[k].len == text.len())
    }
}

// One insertion has one root. Every additional 1024-scalar chunk is a
// child of the preceding chunk, with consecutive scalar IDs throughout.
pub(crate) open spec fn seeded(
    m: Runs, roots: Seq<ElementId>, id: OperationId, stamp: u64, text: Seq<char>,
) -> bool {
    let first = ElementId { insertion: id, character: 0 };
    &&& 0 < text.len() <= u32::MAX as int + 1 && text.len() <= usize::MAX
    &&& roots == seq![first] && m.contains_key(first)
    &&& within_limit(m) && complete(m, id, text)
    &&& chain(m, keys(m, roots), id, stamp, text)
    &&& forall|k: ElementId| #[trigger] m.contains_key(k) ==>
        k.insertion == id && piece(k, m[k], text, stamp)
    &&& full(m, roots) == Seq::new(text.len(), |i: int| ElementId { insertion: id, character: i as u32 })
    &&& text.len() <= 1024 ==> m.dom() == set![first] && m[first].text@ == text
}

proof fn prefix(
    m: Runs, all: Seq<ElementId>, id: OperationId, stamp: u64, text: Seq<char>, n: int,
)
    requires chain(m, all, id, stamp, text), 0 <= n <= all.len(),
    ensures ({
        let end = if n < all.len() { n * 1024 } else { text.len() as int };
        flatten(m, all.take(n)) == Seq::new(end as nat, |i: int| ElementId {
            insertion: id, character: i as u32,
        })
    }),
    decreases n,
{
    let xs = flatten(m, all.take(n));
    if n > 0 {
        prefix(m, all, id, stamp, text, n-1);
        let k = all[n-1];
        let prior = flatten(m, all.take(n-1));
        let end = if n < all.len() { n * 1024 } else { text.len() as int };
        assert(k.character == (n-1) * 1024);
        assert(all.take(n).last() == k);
        assert(all.take(n).drop_last() =~= all.take(n-1));
        assert(xs == prior + chunk(k, m[k].len));
        assert(prior.len() == k.character);
        assert(xs.len() == end);
        assert forall|i: int| 0 <= i < xs.len() implies
            #[trigger] xs[i] == (ElementId { insertion: id, character: i as u32 }) by {
            if i < prior.len() { assert(xs[i] == prior[i]); }
            else { assert(xs[i] == chunk(k, m[k].len)[i-prior.len()]); }
        }
    }
    assert(xs =~= Seq::new(xs.len(), |i: int| ElementId { insertion: id, character: i as u32 }));
}

pub(crate) proof fn inserted(
    m: Runs, roots: Seq<ElementId>, id: OperationId, stamp: u64, text: Seq<char>,
)
    requires
        0 < text.len() <= u32::MAX as int + 1, text.len() <= usize::MAX,
        forest(m, roots), attached(Map::empty(), seq![], m, roots, None,
            ElementId { insertion: id, character: 0 }, stamp, text, 0),
    ensures seeded(m, roots, id, stamp, text), within_limit(m),
{
    let first = ElementId { insertion: id, character: 0 };
    assert(ids(m, roots, None) == Seq::<ElementId>::empty().insert(0, first));
    assert(roots =~= seq![first]);
    let all = keys(m, roots);
    replica_walk::start(m, roots);
    crate::tail_chain::suffix(m, roots, 0, first, stamp, text);
    assert(chain(m, all, id, stamp, text));
    prefix(m, all, id, stamp, text, all.len() as int);
    assert(all.take(all.len() as int) =~= all);
    crate::chain_capacity::representable(m, roots);
    if text.len() <= 1024 {
        replica_walk::complete(m, roots);
        assert(piece(first, m[first], text, stamp));
        assert(all.len() == 1);
        assert(all[0] == first);
        assert(all.to_set() =~= set![first]);
        assert(m[first].text@ =~= text);
    }
}

pub(crate) proof fn display(
    m: Runs, roots: Seq<ElementId>, id: OperationId, stamp: u64, text: Seq<char>, groups: &Groups,
)
    requires seeded(m, roots, id, stamp, text), forest(m, roots),
    ensures visible(m, roots, groups) == if groups.inactive(id) { seq![] } else { full(m, roots) },
        scalar_text::text(m, roots, groups) == if groups.inactive(id) { seq![] } else { text },
{
    let all = full(m, roots);
    let set = population(m, groups);
    let shown = !groups.inactive(id);
    size(m, roots, groups);
    assert forall|i: int| 0 <= i < all.len() implies {
        let e = #[trigger] all[i];
        &&& set.contains(e) == shown
        &&& scalar_text::scalar(m, e) == text[i]
    } by {
        let e = all[i];
        assert(e.insertion == id && e.character == i);
        assert(covered(m, e));
        let k = choose|k: ElementId| #[trigger] owner(m, k, e);
        assert(piece(k, m[k], text, stamp));
        assert(current(m, groups)(k) == shown);
        if set.contains(e) {
            let q = choose|q: ElementId| #[trigger] owner(m, q, e) && current(m, groups)(q);
            assert(q == k);
        }
        scalar_text::value(m, k, e);
    }
    crate::scalar_filter::uniform(all, |e: ElementId| set.contains(e), shown);
    assert(visible(m, roots, groups) == if shown { all } else { seq![] });
    assert(scalar_text::text(m, roots, groups) =~= if shown { text } else { seq![] });
}
}
