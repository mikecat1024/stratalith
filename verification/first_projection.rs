use crate::{
    DocumentEdit, DocumentOperation, FIRST_TEXT, NodeKind, OperationId, ROOT_PARAGRAPH,
    catalog::{self, Events, Table}, current_text::{at, current}, document_patch::initial,
    kind, materialize::rendered, propose::Sites, rebuild::History,
    replay_layout::{first_layout, scan, scan_witness, structure::Structure},
    scan_order::{canonical, stamps}, stream::source, text_reads,
};
use vstd::prelude::*;

verus! {
pub(crate) open spec fn first(h: &History, id: OperationId, text: Seq<char>, visible: bool) -> bool {
    let log = h.log;
    let texts = h.effects.texts@;
    &&& h.linked()
    &&& h.index@ == set![(id.sequence, id)]
    &&& log.index().contains_key(id) && log.index()[id] == 0
    &&& log.entries().len() > 0 && log.entries()[0].id == id && initial(log.entries()[0], text)
    &&& visible == !h.effects.undone.inactive(id)
    &&& texts.contains_key(FIRST_TEXT)
    &&& texts[FIRST_TEXT].rendered() == if visible { text } else { seq![] }
}

proof fn patch(
    s: &Structure, init: Table, input: Events, op: DocumentOperation, text: Seq<char>, visible: bool,
)
    requires catalog::initial(init), initial(op, text), input == seq![(op, visible)],
        scan::resolved(s, init, input, 1),
    ensures
        catalog::initial(s.kinds@), !s.removed.keys().contains(ROOT_PARAGRAPH),
        s.removed.keys().contains(FIRST_TEXT) == !visible,
        crate::replay_layout::describes(seq![(FIRST_TEXT, Some(ROOT_PARAGRAPH), None, visible)], s.layout),
{
    let before = catalog::seed(init);
    let after = catalog::replay(init, input, 1);
    assert(input[0] == (op, visible));
    reveal_with_fuel(catalog::replay, 2);
    assert(after == catalog::applied(before, op, visible));
    if let DocumentEdit::Patch(xs) = op.edit {
        let placed = catalog::step(before, xs@[0], visible);
        let defined = catalog::step(placed, xs@[1], visible);
        reveal_with_fuel(catalog::patch, 4);
        assert(after == catalog::step(defined, xs@[2], visible));
        assert(after == defined);
        assert(after.0.dom() =~= init.dom());
        assert(after.2 =~= seq![(FIRST_TEXT, Some(ROOT_PARAGRAPH), None, visible)]);
    }
}

proof fn one(h: &History, id: OperationId, text: Seq<char>, visible: bool)
    requires first(h, id, text, visible),
    ensures
        stamps(h.index@).len() == 1,
        scan::events(h.log, &h.effects.undone, stamps(h.index@)) ==
            seq![(h.log.entries()[0], visible)],
{
    hide(History::linked);
    let p = (id.sequence, id);
    let single = seq![p];
    assert(single.len() == 1 && single[0] == p);
    single.to_set_ensures();
    assert(single.contains(p));
    assert forall|q: (u64, OperationId)| single.contains(q) implies q == p by {
        assert(single[single.index_of(q)] == q);
        assert(single.index_of(q) == 0);
    }
    assert(single.to_set() =~= h.index@);
    assert(scan::sorted(h.index@, single));
    canonical(h.index@, single);
    let rows = stamps(h.index@);
    let input = scan::events(h.log, &h.effects.undone, rows);
    let op = h.log.entries()[0];
    assert(rows[0] == p);
    assert(input[0] == (op, visible));
    assert(input =~= seq![(op, visible)]);
}

// The index has one stamp regardless of the number of later reversals.
// With the patch hidden, its seeded leaf and its original identity survive
// in the layout but the empty rendered body keeps it out of the document.
pub(crate) proof fn visible_sites(
    h: &History, id: OperationId, text: Seq<char>, visible: bool,
    xs: Sites, kinds: Table, flag: bool,
)
    requires first(h, id, text, visible), h.shown(xs, kinds, flag),
    ensures xs == scan_witness::sites(visible), catalog::initial(kinds), !flag,
{
    hide(History::linked);
    hide(crate::log_activity::canonical);
    let s = choose|s: Structure| #[trigger] h.displayed(&s, xs, kinds, flag);
    one(h, id, text, visible);
    let rows = stamps(h.index@);
    let input = scan::events(h.log, &h.effects.undone, rows);
    let op = h.log.entries()[0];
    let init = choose|t: Table| catalog::initial(t)
        && #[trigger] scan::resolved(&s, t, input, rows.len() as int);
    patch(&s, init, input, op, text, visible);
    first_layout::unchanged(s.layout, visible);
    scan_witness::initial_walk(&s, &h.effects.texts, xs, flag, visible);
}

pub(crate) open spec fn contents(values: Seq<NodeKind>, text: Seq<char>, visible: bool) -> bool {
    &&& values.len() == (if visible { 2nat } else { 1nat })
    &&& values[0] == NodeKind::Paragraph(kind::Paragraph)
    &&& visible ==> (values[1] matches NodeKind::Text(t) && t.0@ == text)
}

pub(crate) proof fn materialized(
    h: &History, id: OperationId, text: Seq<char>, visible: bool,
    xs: Sites, kinds: Table, flag: bool, values: Seq<NodeKind>,
)
    requires first(h, id, text, visible), h.shown(xs, kinds, flag),
        current(&h.effects.texts, xs, source(kinds, flag), values),
    ensures contents(values, text, visible), xs == scan_witness::sites(visible), !flag,
{
    hide(History::shown);
    hide(History::linked);
    visible_sites(h, id, text, visible, xs, kinds, flag);
    let texts = &h.effects.texts;
    assert(xs[0].0 == ROOT_PARAGRAPH);
    assert(at(texts, xs, kinds, values, 0));
    if visible {
        assert(xs[1].0 == FIRST_TEXT);
        assert(at(texts, xs, kinds, values, 1));
        let v = choose|v: Option<String>| #[trigger] text_reads::body(texts, FIRST_TEXT, v)
            && values[1] == rendered(kinds[FIRST_TEXT], v);
        assert(v.is_some() && v.unwrap()@ == text);
    }
}
}
