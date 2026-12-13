use crate::{
    Affinity, Edit, EditError, NodeId, NodeKind, NodeMap, TextBlockPosition,
    cursor::{node_width, subtree_width}, first_applied::installed, first_steps::hidden,
    forest::{edge, forest}, mutation::{changed, permitted}, offset::{deletion_log, location},
    projection_trace::{consistent, effect, state}, remap::Change, replica_write::Projection,
    reservations::plan, structural_batch::{outcome, trace}, trace::single_replace, tree::Staged,
};
use vstd::prelude::*;

verus! {
pub(crate) open spec fn changes(k: NodeKind) -> Seq<Change> {
    let len = node_width(k);
    if len == 0 { seq![] } else {
        seq![Change::Delete { block: NodeId(0), start: 0, end: len as usize }]
    }
}

pub(crate) proof fn applied(
    before: Projection, after: Projection, k: NodeKind, proposed: NodeMap,
    xs: Seq<Edit>, answer: Result<Seq<Change>, EditError>,
)
    requires
        installed(before, k), consistent(state(after)), xs == seq![Edit::RemoveNode(NodeId(1))],
        effect(state(before), state(after), xs, proposed.keys(), answer),
    ensures answer == Ok(changes(k)), hidden(after, true),
{
    let doc = before.document;
    let root = NodeId(0);
    let leaf = NodeId(1);
    reveal_with_fuel(plan, 2);
    assert(plan(2, before.known@, proposed.keys(), xs, 1) == Ok(Map::empty()));
    assert(!single_replace(xs));
    let out = if answer.is_ok() { Some((after.document, answer.unwrap())) } else { None };
    assert(outcome(doc, xs, out));
    let ss = choose|ss: Seq<Staged>| #[trigger] trace(doc, xs, ss, out);
    let m = ss[0].document.arena.nodes@;
    assert(m.contains_key(root.0) && m.contains_key(leaf.0));
    assert(permitted(ss[0].document, xs[0]));
    if answer.is_err() {
        assert(ss.last() == ss[0]);
        assert(false);
    }
    assert(changed(ss[0], ss[1], xs[0]));

    // Cutting the leaf unlinks the paragraph's only child. Its binding
    // stays in the projection so a later redo can reclaim the same ID.
    let n = after.document.arena.nodes@;
    assert(after.known@ =~= before.known@);
    assert(n.contains_key(root.0) && !n.contains_key(leaf.0));
    assert(n.dom() =~= set![0u64]);
    assert(after.document.blocks@.contains(root));
    assert(n[0].parent.is_none());
    assert(crate::prune::unlinked(m[0].children@, n[0].children@, leaf));
    assert(n[0].children@.len() == 0);
    assert(hidden(after, true));

    // The deletion range is measured in the tree before removing the leaf.
    let d = choose|d: Map<u64, nat>| #[trigger] forest(m, d);
    assert(ss[1].changes@ == deletion_log(m, d, leaf, ss[0].changes@));
    assert(!crate::removals::block_root(m, leaf));
    assert(answer.unwrap() == ss[1].changes@);
    assert(edge(m, 0, leaf, d));
    reveal_with_fuel(crate::ancestor::nearest, 2);
    reveal_with_fuel(crate::cursor::pending_offset, 2);
    reveal_with_fuel(crate::cursor::pending_width, 2);
    assert(crate::traversal::advance(m, seq![root], true) =~= seq![leaf]);
    assert(location(m, d, leaf) == Some(TextBlockPosition {
        block: root, offset: 0, affinity: Affinity::Downstream,
    }));
    assert(subtree_width(m, leaf) == node_width(k));
    assert(answer.unwrap() =~= changes(k));
}
}
