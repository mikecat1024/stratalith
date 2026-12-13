use crate::{
    Document, Edit, NodeKind, cursor::node_width, cuts::removals, structural_width::{budget, cost},
};
use vstd::prelude::*;

verus! {
pub(crate) open spec fn amount(kinds: Seq<NodeKind>, n: int) -> nat
    recommends 0 <= n <= kinds.len(),
    decreases n,
{
    if n <= 0 { 0 } else { amount(kinds, n-1) + node_width(kinds[n-1]) }
}

proof fn suffix(xs: Seq<Edit>, ys: Seq<Edit>, i: int)
    requires 0 <= i <= xs.len() + ys.len(),
    ensures budget(xs+ys, i) == if i < xs.len() {
        budget(xs, i) + budget(ys, 0)
    } else { budget(ys, i-xs.len()) },
    decreases xs.len() + ys.len() - i,
{
    if i < xs.len() + ys.len() {
        suffix(xs, ys, i+1);
        if i < xs.len() {
            assert((xs+ys)[i] == xs[i]);
        } else {
            assert((xs+ys)[i] == ys[i-xs.len()]);
        }
    }
}

pub(crate) proof fn added(xs: Seq<Edit>, e: Edit)
    ensures budget(xs.push(e), 0) == budget(xs, 0) + cost(e),
{
    suffix(xs, seq![e], 0);
    assert(xs.push(e) =~= xs+seq![e]);
    assert(budget(seq![e], 1) == 0);
}

proof fn zero(doc: Document, keep: Map<u64, ()>, cuts: Seq<Edit>, i: int)
    requires removals(doc, keep, cuts), 0 <= i <= cuts.len(),
    ensures budget(cuts, i) == 0,
    decreases cuts.len() - i,
{
    if i < cuts.len() {
        assert(cuts[i] is RemoveNode);
        zero(doc, keep, cuts, i+1);
    }
}

pub(crate) proof fn prefixed(doc: Document, keep: Map<u64, ()>, cuts: Seq<Edit>, xs: Seq<Edit>)
    requires removals(doc, keep, cuts),
    ensures budget(cuts+xs, 0) == budget(xs, 0),
{
    zero(doc, keep, cuts, 0);
    suffix(cuts, xs, 0);
}
}
