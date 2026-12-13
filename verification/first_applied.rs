use crate::{
    Affinity, Edit, EditError, FIRST_TEXT, NodeId, NodeKind, NodeMap, ROOT_PARAGRAPH,
    TextBlockPosition, construction::paragraph, cursor::node_width, first_steps::hidden,
    forest::{edge, forest}, mutation::{changed, permitted}, offset::{insertion_log, location},
    projection_trace::{consistent, effect, state}, registry::approved, remap::Change, replica_write::Projection,
    reservations::plan, structural_batch::{outcome, trace}, trace::single_replace, tree::Staged,
};
use vstd::prelude::*;

verus! {
pub(crate) open spec fn insertion(k: NodeKind) -> Edit {
    Edit::InsertNode { id: NodeId(1), parent: Some(NodeId(0)), index: 0, kind: k }
}

pub(crate) open spec fn changes(k: NodeKind) -> Seq<Change> {
    let len = node_width(k);
    if len == 0 { seq![] } else {
        seq![Change::Insert { block: NodeId(0), offset: 0, len: len as usize }]
    }
}

pub(crate) open spec fn installed(after: Projection, k: NodeKind) -> bool {
    let m = after.document.arena.nodes@;
    &&& after.known@ == Map::empty().insert(ROOT_PARAGRAPH, NodeId(0)).insert(FIRST_TEXT, NodeId(1))
    &&& m[0].id == NodeId(0) && m[1].id == NodeId(1) && m[1].kind == k
    &&& k matches NodeKind::Text(t) && paragraph(after.document, t.0@, changes(k))
}

pub(crate) proof fn applied(
    before: Projection, after: Projection, known: bool, k: NodeKind, proposed: NodeMap,
    xs: Seq<Edit>, answer: Result<Seq<Change>, EditError>,
)
    requires
        hidden(before, known), consistent(state(after)), k is Text, xs == seq![insertion(k)],
        proposed.key(NodeId(1)) == Some(FIRST_TEXT),
        effect(state(before), state(after), xs, proposed.keys(), answer),
    ensures answer == Ok(changes(k)), installed(after, k),
{
    let doc = before.document;
    let next = doc.arena.next_id;
    let prior = before.known@;
    let both = Map::empty().insert(ROOT_PARAGRAPH, NodeId(0)).insert(FIRST_TEXT, NodeId(1));
    let fresh = if known { Map::empty() } else { Map::empty().insert(FIRST_TEXT, NodeId(1)) };

    // The first insertion reserves ID 1. A later insertion must present
    // the same key and consumes no further ID.
    assert(ROOT_PARAGRAPH != FIRST_TEXT);
    if known {
        assert(next == 2 && prior == both);
        assert(prior[FIRST_TEXT] == NodeId(1));
    } else {
        assert(next == 1 && !prior.contains_key(FIRST_TEXT));
    }
    assert(approved(next, prior, Map::empty(), NodeId(1), FIRST_TEXT));
    reveal_with_fuel(plan, 2);
    assert(plan(next, prior, proposed.keys(), xs, 1) == Ok(fresh));
    assert(prior.union_prefer_right(fresh) =~= both);
    assert(!single_replace(xs));
    let out = if answer.is_ok() { Some((after.document, answer.unwrap())) } else { None };
    assert(outcome(doc, xs, out));
    let ss = choose|ss: Seq<Staged>| #[trigger] trace(doc, xs, ss, out);
    let m = ss[0].document.arena.nodes@;
    assert(m.contains_key(0) && !m.contains_key(1));
    assert(permitted(ss[0].document, xs[0]));
    if answer.is_err() {
        assert(ss.last() == ss[0]);
        assert(false);
    }
    assert(changed(ss[0], ss[1], xs[0]));
    let n = after.document.arena.nodes@;
    assert(after.known@ == both && after.document.arena.next_id == 2);
    assert(n.dom() =~= set![0u64, 1u64]);
    assert(n[0].children@ =~= seq![NodeId(1)]);

    let d = choose|d: Map<u64, nat>| #[trigger] forest(n, d);
    assert(ss[1].changes@ == insertion_log(n, d, NodeId(1), ss[0].changes@));
    assert(edge(n, 0, NodeId(1), d));
    reveal_with_fuel(crate::ancestor::nearest, 2);
    reveal_with_fuel(crate::cursor::pending_offset, 2);
    assert(crate::traversal::advance(n, seq![NodeId(0)], true) =~= seq![NodeId(1)]);
    assert(location(n, d, NodeId(1)) == Some(TextBlockPosition {
        block: NodeId(0), offset: 0, affinity: Affinity::Downstream,
    }));
    assert(answer.unwrap() =~= changes(k));
}
}
