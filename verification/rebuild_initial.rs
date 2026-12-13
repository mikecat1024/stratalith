use crate::{
    EditError, NodeId, NodeKind, NodeMap, ROOT_PARAGRAPH, current_text::{at, current},
    diff_budget::amount, diff_witness::{blank, published, success}, dispatch::ChangeSet, forest::forest,
    kind, numbering::cursor, projection_trace::{consistent, state}, propose::Sites, rebuild::History,
    reconstruct::rebuilt, replay_layout::{scan_witness, walk::keys},
    replica_write::{Destination, Projection}, selective, stream::{Source, source}, structural_log,
    structural_width::fits, tree::empty, visible_install::aligned,
};
use std::collections::BTreeSet;
use vstd::prelude::*;

verus! {
type Answer = Result<Option<ChangeSet>, EditError>;

proof fn root(h: &History, sites: Sites, kinds: Source, flag: bool, values: Seq<NodeKind>)
    requires
        h.index@ == Set::empty(), h.effects.texts@ == Map::empty(),
        h.shown(sites, kinds, flag),
        current(&h.effects.texts, sites, source(kinds, flag), values),
    ensures
        sites == seq![(ROOT_PARAGRAPH, None)], !flag,
        values == seq![NodeKind::Paragraph(kind::Paragraph)],
        amount(values, values.len() as int) == 0,
{
    scan_witness::empty(h, sites, kinds, flag);
    assert(at(&h.effects.texts, sites, kinds, values, 0));
    assert(values =~= seq![NodeKind::Paragraph(kind::Paragraph)]);
    reveal_with_fuel(amount, 2);
}

proof fn installed(
    h: &History, before: Projection, after: Projection, seed: NodeMap, ids: NodeMap, result: Answer,
)
    requires
        h.index@ == Set::empty(), h.effects.texts@ == Map::empty(), h.covered(), blank(before),
        h.outcome(before, after, seed, ids, result),
    ensures
        result matches Ok(Some(cs)) && cs.0@.len() == 0,
        after.can_stage(), consistent(state(after)), aligned(state(after), ids), published(after, ROOT_PARAGRAPH),
        ids.key(NodeId(0)) == Some(ROOT_PARAGRAPH), ids.back(ROOT_PARAGRAPH) == Some(NodeId(0)),
        forall|local: NodeId| #[trigger] ids.key(local).is_some()
            ==> after.document.arena.nodes@.contains_key(local.0),
{
    let texts = &h.effects.texts;
    let (sites, kinds, flag) = choose|sites: Sites, kinds: Source, flag: bool| {
        &&& #[trigger] h.shown(sites, kinds, flag)
        &&& crate::current_text::result(before, after, seed, ids, texts, sites, kinds, flag, result)
    };
    scan_witness::empty(h, sites, kinds, flag);
    assert(keys(sites)[0] == ROOT_PARAGRAPH);
    reveal_with_fuel(cursor, 2);
    assert(cursor(before, keys(sites), sites.len() as int) == 1);
    let values = choose|vs: Seq<NodeKind>| #[trigger] current(texts, sites, source(kinds, flag), vs)
        && rebuilt(before, after, seed, ids, sites, vs, result);
    root(h, sites, kinds, flag, values);
    success(before, after, seed, ids, ROOT_PARAGRAPH, sites, values, result);
}

// No input callbacks or assumed width budget. The seeded placement and
// the empty text table determine the only possible structural insertion.
pub(crate) fn initial() -> (out: (Projection, NodeMap, Answer, Option<NodeId>))
    ensures
        out.2 matches Ok(Some(cs)) && cs.0@.len() == 0,
        out.0.can_stage(), consistent(state(out.0)), aligned(state(out.0), out.1), published(out.0, ROOT_PARAGRAPH),
        out.1.key(NodeId(0)) == Some(ROOT_PARAGRAPH), out.1.back(ROOT_PARAGRAPH) == Some(NodeId(0)),
        out.3 == Some(NodeId(0)),
        forall|local: NodeId| #[trigger] out.1.key(local).is_some()
            ==> out.0.document.arena.nodes@.contains_key(local.0),
{
    let (log, effects) = selective::empty();
    let index = BTreeSet::new();
    let history = History { log: &log, effects: &effects, index: &index };
    let doc = empty();
    let mut active = NodeMap::default();
    assert(forest(doc.arena.nodes@, Map::empty()));
    assert(active.covers(doc));
    let mut view = active.project(doc).unwrap();
    let ghost before = view;
    let ghost seed = active;
    proof {
        structural_log::empty(&log);
        history.inputs();
        assert(consistent(state(view)));
        assert(view.known@ =~= Map::empty());
        assert(blank(view));
        assert(aligned(state(view), active));
        assert(fits(view.document, 0));
        assert forall|sites: Sites, kinds: Source, flag: bool, values: Seq<NodeKind>|
            #[trigger] history.shown(sites, kinds, flag)
            && #[trigger] current(&effects.texts, sites, source(kinds, flag), values)
            implies fits(view.document, amount(values, values.len() as int)) by {
            root(&history, sites, kinds, flag, values);
        }
    }
    let mut target = Destination::begin(&mut view, false);
    let fresh = target.view().unissued_node_ids();
    let result = history.update(&mut target, &mut active, fresh);
    target.finish(result.is_ok());
    proof { installed(&history, before, view, seed, active, result); }
    let assigned = view.assigned(&ROOT_PARAGRAPH);
    (view, active, result, assigned)
}
}
