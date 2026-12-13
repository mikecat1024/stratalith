use super::{
    Move, NodeKind, OperationId, accepted_sites, admission::decision, builtin::CARET_PARAGRAPH,
    caret_repair, describes, pending, project, structure::Structure, walk::{self, Frame, Site},
};
use vstd::prelude::*;

verus! {
// Remove the local closure from the walk trace. A displayed site needs an
// admitted kind, and the text-block flag must follow that same decision.
#[verifier::prophetic]
pub(crate) open spec fn visit<A: Fn(&Structure, Site, &NodeKind) -> bool, F: Fn(OperationId) -> Option<bool>>(
    s: &Structure, allowed: A, live: F, a: Frame, b: Frame,
) -> bool {
    let site = a.0.last();
    walk::advance(&s.layout, a, b, decision(s, site, allowed, live, None),
        exists|text: bool| #[trigger] decision(s, site, allowed, live, Some(text))
            && b.2 == (a.2 || text))
}

#[verifier::prophetic]
pub(crate) open spec fn projection<
    A: Fn(&Structure, Site, &NodeKind) -> bool, F: Fn(OperationId) -> Option<bool>,
>(
    s: &Structure, allowed: A, live: F, sites: Seq<Site>, flag: bool,
) -> bool {
    &&& walk::ordered(sites) && sites.len() > 0
    &&& flag ==> sites.last() == (CARET_PARAGRAPH, None)
    &&& forall|i: int| 0 <= i < sites.len() ==>
        (flag && i == sites.len()-1) || s.kinds@.contains_key((#[trigger] sites[i]).0)
    &&& exists|h: Seq<Frame>| #![trigger h.last()] {
        let last = h.last();
        &&& h.len() > 0
        &&& pending::appended(seq![], h[0].0, s.layout.list(None), None)
        &&& h[0].1 == seq![] && !h[0].2
        &&& forall|i: int| 1 <= i < h.len() ==>
            visit(s, allowed, live, h[i-1], #[trigger] h[i])
        &&& last.0.len() == 0 && flag == !last.2
        &&& sites == if flag { caret_repair::repaired(last.1, CARET_PARAGRAPH) } else { last.1 }
    }
}

pub(crate) proof fn expose<
    A: Fn(&Structure, Site, &NodeKind) -> bool, F: Fn(OperationId) -> Option<bool>,
    C: Fn(Site) -> Option<bool>,
>(
    s: &Structure, allowed: A, live: F, classify: C, sites: Seq<Site>, flag: bool,
)
    requires
        exists|ops: Seq<Move>| #[trigger] describes(ops, s.layout),
        forall|site: Site, r: Option<bool>| #[trigger] classify.ensures((site,), r)
            ==> decision(s, site, allowed, live, r) && (r.is_some() ==> s.kinds@.contains_key(site.0)),
        walk::ordered(sites), walk::projected(&s.layout, classify, sites, flag),
    ensures projection(s, allowed, live, sites, flag),
{
    let ops = choose|ops: Seq<Move>| #[trigger] describes(ops, s.layout);
    project(ops, s.layout, classify, sites, flag);
    accepted_sites::covered(ops, classify, sites, flag);
    assert forall|i: int| 0 <= i < sites.len() implies
        (flag && i == sites.len()-1) || s.kinds@.contains_key((#[trigger] sites[i]).0) by {
        if !flag || i != sites.len()-1 {
            assert(accepted_sites::accepted(classify, sites[i]));
            let b = choose|b: bool| #[trigger] classify.ensures((sites[i],), Some(b));
        }
    }
    let h = choose|h: Seq<Frame>| {
        let last = h.last();
        &&& #[trigger] walk::trace(&s.layout, classify, h)
        &&& last.0.len() == 0 && flag == !last.2
        &&& sites == if flag { caret_repair::repaired(last.1, CARET_PARAGRAPH) } else { last.1 }
    };
    assert forall|i: int| 1 <= i < h.len() implies
        visit(s, allowed, live, h[i-1], #[trigger] h[i]) by {
        let a = h[i-1];
        let b = h[i];
        let site = a.0.last();
        assert(walk::step(&s.layout, classify, a, b));
        if b.1 != a.1 {
            let text = choose|t: bool| #[trigger] classify.ensures((site,), Some(t)) && b.2 == (a.2 || t);
            assert(decision(s, site, allowed, live, Some(text)));
        }
    }
}
}
