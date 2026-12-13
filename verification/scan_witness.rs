use super::{
    FIRST_TEXT, ROOT_PARAGRAPH, Site, admission::decision, admitted::{projection, visit},
    builtin::CARET_PARAGRAPH, caret_repair, first_layout, initial, no_child, pending,
    scan, structure::Structure, walk::Frame,
};
use crate::{
    NodeKind, OperationId, catalog, kind, rebuild::History, scan_order,
    text_reads::{Texts, active},
};
use vstd::prelude::*;

verus! {
pub(crate) open spec fn sites(show: bool) -> Seq<Site> {
    let root = (ROOT_PARAGRAPH, None);
    if show { seq![root, (FIRST_TEXT, Some(ROOT_PARAGRAPH))] } else { seq![root] }
}

// A structural replay with the initial two placements always visits
// exactly two sites. Hiding the leaf cannot remove the caret host.
pub(crate) proof fn initial_walk(
    s: &Structure, texts: &Texts, xs: Seq<Site>, repaired: bool, show: bool,
)
    requires
        s.valid(), initial(s.layout), catalog::initial(s.kinds@),
        !s.removed.keys().contains(ROOT_PARAGRAPH),
        show == (!s.removed.keys().contains(FIRST_TEXT) || active(texts, FIRST_TEXT) == Some(true)),
        projection(s, texts, xs, repaired),
    ensures xs == sites(show), !repaired,
{
    no_child(s.layout, Some(FIRST_TEXT));
    let h = choose|h: Seq<Frame>| #![trigger h.last()] {
        let last = h.last();
        &&& h.len() > 0
        &&& pending::appended(seq![], h[0].0, s.layout.list(None), None)
        &&& h[0].1 == seq![] && !h[0].2
        &&& forall|i: int| 1 <= i < h.len() ==>
            visit(s, texts, h[i-1], #[trigger] h[i])
        &&& last.0.len() == 0 && repaired == !last.2
        &&& xs == if repaired { caret_repair::repaired(last.1, CARET_PARAGRAPH) } else { last.1 }
    };
    let root = (ROOT_PARAGRAPH, None);
    let text = (FIRST_TEXT, Some(ROOT_PARAGRAPH));
    assert(h[0].0.last() == root);
    assert(h.len() > 1);
    assert(!decision(s, root, texts, None));
    assert(!decision(s, root, texts, Some(false)));
    assert(visit(s, texts, h[0], h[1]));
    assert(h[1].2 && h[1].1 == seq![root]);
    assert(h[1].0.last() == text);
    assert(h.len() > 2);
    assert(visit(s, texts, h[1], h[2]));
    if show {
        assert(!decision(s, text, texts, None));
        assert(h[2].1 =~= seq![root, text]);
    } else {
        assert forall|b: bool| !#[trigger] decision(s, text, texts, Some(b)) by {};
        assert(h[2].1 == h[1].1);
    }
    assert(h[2].0.len() == 0);
    if h.len() > 3 { assert(visit(s, texts, h[2], h[3])); }
    assert(h.last() == h[2]);
}

pub(crate) proof fn empty(
    history: &History, xs: Seq<Site>, kinds: catalog::Table, flag: bool,
)
    requires history.index@ == Set::empty(), history.effects.texts@ == Map::empty(),
        history.shown(xs, kinds, flag),
    ensures xs == sites(false), !flag, catalog::initial(kinds),
        kinds.contains_key(ROOT_PARAGRAPH), kinds[ROOT_PARAGRAPH] == NodeKind::Paragraph(kind::Paragraph),
{
    let s = choose|s: Structure| #[trigger] history.displayed(&s, xs, kinds, flag);
    let rows = scan_order::stamps(history.index@);
    assert(Seq::<(u64, OperationId)>::empty().to_set() =~= history.index@);
    scan_order::canonical(history.index@, seq![]);
    let input = scan::events(history.log, &history.effects.undone, rows);
    let init = choose|init: catalog::Table| catalog::initial(init)
        && #[trigger] scan::resolved(&s, init, input, rows.len() as int);
    assert(s.represents(catalog::seed(init)));
    first_layout::seeded(s.layout);
    initial_walk(&s, &history.effects.texts, xs, flag, false);
}
}
