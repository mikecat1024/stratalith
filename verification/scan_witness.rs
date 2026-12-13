use super::{
    FIRST_TEXT, ROOT_PARAGRAPH, Revision, Site, admission::{self, decision}, admitted::visit,
    builtin::CARET_PARAGRAPH, caret_repair, describes, pending, prefix, scan, structure::Structure,
    walk::Frame,
};
use crate::{NodeKind, OperationId, OperationLog, UndoState, catalog};
use std::collections::BTreeSet;
use vstd::prelude::*;

verus! {
pub(crate) fn empty() -> (out: (Option<Structure>, Vec<Site>, bool))
    ensures
        out.0.is_some(), out.0.unwrap().valid(),
        catalog::initial(out.0.unwrap().kinds@),
        out.0.unwrap().removed.keys() == set![FIRST_TEXT],
        !out.0.unwrap().removed.keys().contains(ROOT_PARAGRAPH),
        describes(seq![], out.0.unwrap().layout),
        out.1@ == seq![(ROOT_PARAGRAPH, None)], !out.2,
{
    let log = OperationLog::default();
    let groups = UndoState::default();
    let index = BTreeSet::new();
    let state = scan::replay(&log, &groups, &index);
    assert(scan::covered(&log, index@));
    let s = state.as_ref().unwrap();
    proof {
        let rows = crate::scan_order::stamps(index@);
        assert(Seq::<(u64, OperationId)>::empty().to_set() =~= index@);
        crate::scan_order::canonical(index@, seq![]);
        let init = choose|init: catalog::Table| catalog::initial(init)
            && #[trigger] scan::resolved(s, init, scan::events(&log, &groups, rows), rows.len() as int);
        assert(s.represents(catalog::seed(init)));
        assert(describes(seq![], s.layout));
    }
    let allowed = |_: &Structure, _: Site, _: &NodeKind| -> (r: bool) ensures r, { true };
    let live = |_: OperationId| -> (r: Option<bool>) ensures r == None, { None };
    let (sites, repaired) = admission::visible(s, &allowed, &live);
    proof {
        let revisions = choose|h: Seq<Revision>| #[trigger] prefix(seq![], h, 0) && h.last().0 == s.layout;
        assert(super::initial(s.layout));
        let h = choose|h: Seq<Frame>| #![trigger h.last()] {
            let last = h.last();
            &&& h.len() > 0
            &&& pending::appended(seq![], h[0].0, s.layout.list(None), None)
            &&& h[0].1 == seq![] && !h[0].2
            &&& forall|i: int| 1 <= i < h.len() ==>
                visit(s, allowed, live, h[i-1], #[trigger] h[i])
            &&& last.0.len() == 0 && repaired == !last.2
            &&& sites@ == if repaired { caret_repair::repaired(last.1, CARET_PARAGRAPH) } else { last.1 }
        };
        let root = (ROOT_PARAGRAPH, None);
        let text = (FIRST_TEXT, Some(ROOT_PARAGRAPH));
        assert(h[0].0.last() == root);
        assert(h.len() > 1);
        assert(!decision(s, root, allowed, live, None));
        assert(!decision(s, root, allowed, live, Some(false)));
        assert(visit(s, allowed, live, h[0], h[1]));
        assert(h[1].2 && h[1].1 == seq![root]);
        assert(h[1].0.last() == text);
        assert(h.len() > 2);
        assert forall|b: bool| !#[trigger] decision(s, text, allowed, live, Some(b)) by {};
        assert(visit(s, allowed, live, h[1], h[2]));
        assert(h[2].0.len() == 0);
        if h.len() > 3 { assert(visit(s, allowed, live, h[2], h[3])); }
        assert(h.last() == h[2]);
    }
    (state, sites, repaired)
}
}
