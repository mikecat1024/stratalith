use crate::{
    Edit, EditError, NodeId, NodeKind, NodeMap, OperationId, cuts::removals, diff::Diff,
    diff_budget::amount, dispatch::ChangeSet, forest::forest, kind, mutation::{changed, permitted},
    numbering::{cursor, number, prefix}, offset::insertion_log,
    projection_trace::{consistent, effect, state}, propose::{Sites, decision, history, prepared},
    reconstruct::{rebuilt, update}, registry::approved, remap::Change,
    replay_layout::walk::{keys, ordered}, replica_write::{Destination, Projection},
    reservations::plan, structural_batch::{outcome, trace}, structural_width::fits,
    trace::single_replace, tree::{Staged, empty}, visible_install::aligned,
};
use vstd::prelude::*;

verus! {
type Answer = Result<Option<ChangeSet>, EditError>;

spec fn blank(view: Projection) -> bool {
    &&& view.document.arena.nodes@ == Map::empty() && view.document.arena.next_id == 0
    &&& view.document.blocks@.len() == 0 && view.known@ == Map::empty()
}

spec fn insertion() -> Edit {
    Edit::InsertNode {
        id: NodeId(0), parent: None, index: 0, kind: NodeKind::Paragraph(kind::Paragraph),
    }
}

pub(crate) open spec fn published(view: Projection, key: OperationId) -> bool {
    let doc = view.document;
    let m = doc.arena.nodes@;
    &&& doc.blocks@ == seq![NodeId(0)] && doc.arena.next_id == 1
    &&& m.dom() == set![0u64] && m[0].id == NodeId(0)
    &&& m[0].kind == NodeKind::Paragraph(kind::Paragraph)
    &&& m[0].parent.is_none() && m[0].children@.len() == 0
    &&& view.known@ == Map::empty().insert(key, NodeId(0))
}

// An empty tree offers neither a reusable node nor a removal target.
proof fn generated(
    view: Projection, key: OperationId, sites: Sites, kinds: Seq<NodeKind>,
    xs: Seq<Edit>, ids: NodeMap,
)
    requires
        blank(view), sites == seq![(key, None)], kinds == seq![NodeKind::Paragraph(kind::Paragraph)],
        prepared(view, sites, kinds, xs), prefix(view, keys(sites), 1, ids),
    ensures
        xs == seq![insertion()], ids.key(NodeId(0)) == Some(key), ids.back(key) == Some(NodeId(0)),
{
    let h = choose|h: Seq<Diff>| #[trigger] history(view, sites, kinds, h, sites.len() as int)
        && h.last().completed(view.document, xs);
    let d = h.last();
    let cut = choose|cut: Seq<Edit>| #[trigger] removals(view.document, d.keep(), cut)
        && xs == cut + d.added();
    if cut.len() > 0 {
        assert(cut[0] is RemoveNode);
        assert(false);
    }
    assert(keys(sites)[0] == key);
    assert(number(view, keys(sites), 0) == NodeId(0));
    assert(decision(view, sites, kinds, h, 0));
    assert(h[0].at(None) == (0usize, 0usize));
    assert(!h[0].reusable(view.document, NodeId(0), None, kinds[0]));
    assert(d == h[1]);
    assert(d.added() =~= seq![insertion()]);
    assert(xs =~= seq![insertion()]);
}

// Reservation succeeds for any first key. The only possible staged failure
// would have to reject a root paragraph at index zero in an empty document.
proof fn applied(
    before: Projection, after: Projection, key: OperationId, proposed: NodeMap,
    xs: Seq<Edit>, answer: Result<Seq<Change>, EditError>,
)
    requires
        blank(before), xs == seq![insertion()], proposed.key(NodeId(0)) == Some(key),
        effect(state(before), state(after), xs, proposed.keys(), answer),
    ensures answer == Ok(seq![]), published(after, key),
{
    let doc = before.document;
    let known = before.known@;
    let fresh = Map::empty().insert(key, NodeId(0));
    assert(approved(0, known, Map::empty(), NodeId(0), key));
    reveal_with_fuel(plan, 2);
    assert(plan(0, known, proposed.keys(), xs, 1) == Ok(fresh));
    assert(!single_replace(xs));
    let out = if answer.is_ok() { Some((after.document, answer.unwrap())) } else { None };
    assert(outcome(doc, xs, out));
    let ss = choose|ss: Seq<Staged>| #[trigger] trace(doc, xs, ss, out);
    assert(!ss[0].document.arena.nodes@.contains_key(0));
    assert(permitted(ss[0].document, xs[0]));
    if answer.is_err() {
        assert(ss.last() == ss[0]);
        assert(false);
    }
    assert(changed(ss[0], ss[1], xs[0]));
    let m = after.document.arena.nodes@;
    assert(m.dom() =~= set![0u64]);
    assert(after.document.blocks@ =~= seq![NodeId(0)]);
    assert(after.known@ =~= fresh);
    let d = choose|d: Map<u64, nat>| #[trigger] forest(m, d);
    assert(ss[1].changes@ == insertion_log(m, d, NodeId(0), ss[0].changes@));
    assert(answer.unwrap() =~= seq![]);
}

proof fn success(
    before: Projection, after: Projection, seed: NodeMap, ids: NodeMap, key: OperationId,
    sites: Sites, kinds: Seq<NodeKind>, result: Answer,
)
    requires
        blank(before), sites == seq![(key, None)], kinds == seq![NodeKind::Paragraph(kind::Paragraph)],
        rebuilt(before, after, seed, ids, sites, kinds, result),
    ensures
        result matches Ok(Some(cs)) && cs.0@.len() == 0,
        published(after, key), ids.key(NodeId(0)) == Some(key), ids.back(key) == Some(NodeId(0)),
{
    let a = state(before);
    let b = state(after);
    let ks = keys(sites);
    assert forall|i: int| 0 <= i < sites.len() implies #[trigger] cursor(before, ks, i) == 0 by {
        assert(i == 0);
    }
    let (xs, proposed) = choose|xs: Seq<Edit>, proposed: NodeMap| {
        &&& #[trigger] prepared(before, sites, kinds, xs)
        &&& #[trigger] prefix(before, ks, sites.len() as int, proposed)
        &&& result.is_ok() ==> proposed == ids
        &&& match result {
            Ok(None) => xs.len() == 0 && a == b,
            Ok(Some(cs)) => xs.len() > 0 && effect(a, b, xs, proposed.keys(), Ok(cs.0@)),
            Err(e) => effect(a, b, xs, proposed.keys(), Err(e)),
        }
    };
    generated(before, key, sites, kinds, xs, proposed);
    assert(result != Ok(None));
    let reply = match result {
        Ok(value) => Ok(value.unwrap().0@),
        Err(e) => Err(e),
    };
    applied(before, after, key, proposed, xs, reply);
}

pub(crate) fn first(key: OperationId) -> (out: (Projection, NodeMap, Answer, Option<NodeId>))
    ensures
        out.2 matches Ok(Some(cs)) && cs.0@.len() == 0,
        consistent(state(out.0)), aligned(state(out.0), out.1), published(out.0, key),
        out.1.key(NodeId(0)) == Some(key), out.1.back(key) == Some(NodeId(0)),
        out.3 == Some(NodeId(0)),
{
    let doc = empty();
    let mut active = NodeMap::default();
    assert(forest(doc.arena.nodes@, Map::empty()));
    assert(active.covers(doc));
    let mut view = active.project(doc).unwrap();
    let ghost before = view;
    let ghost seed = active;
    let sites = [(key, None)];
    let kinds = vec![NodeKind::Paragraph(kind::Paragraph)];
    let ghost values = kinds@;
    proof {
        assert(consistent(state(view)));
        assert(view.known@ =~= Map::empty());
        assert(blank(view));
        assert(aligned(state(view), active));
        assert(sites@ =~= seq![(key, None)]);
        assert(values =~= seq![NodeKind::Paragraph(kind::Paragraph)]);
        assert(ordered(sites@));
        reveal_with_fuel(amount, 2);
        assert(amount(values, 1) == 0);
        assert(fits(view.document, 0));
    }
    let mut target = Destination::begin(&mut view, false);
    let result = update(&mut target, &mut active, &sites, kinds);
    target.finish(result.is_ok());
    proof {
        success(before, view, seed, active, key, sites@, values, result);
    }
    let assigned = view.assigned(&key);
    (view, active, result, assigned)
}
}
