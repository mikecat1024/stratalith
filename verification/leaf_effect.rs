use crate::{
    Affinity, Document, Edit, NodeId, NodeKind, TextBlockPosition,
    forest::{edge, forest}, kind, mutation::{changed, permitted},
    offset::{inserted, insertion_log, location}, remap::Change,
    structural_batch::{outcome, trace}, tree::{Staged, same_nodes}, wrap::sound,
};
use vstd::prelude::*;

verus! {
pub(crate) open spec fn target(doc: Document, block: NodeId) -> bool {
    let m = doc.arena.nodes@;
    &&& sound(doc) && doc.arena.next_id < u64::MAX
    &&& m.contains_key(block.0) && m[block.0].children@.len() == 0
    &&& m[block.0].kind is Paragraph || m[block.0].kind is Heading
}

pub(crate) open spec fn edit(doc: Document, block: NodeId, body: String) -> Edit {
    Edit::InsertNode {
        id: NodeId(doc.arena.next_id), parent: Some(block), index: 0,
        kind: NodeKind::Text(kind::Text(body)),
    }
}

// Only the target's child list changes among the old nodes. The block
// retains its position in its parent, including when it is a root.
pub(crate) open spec fn added(doc: Document, block: NodeId, body: String, after: Document) -> bool {
    let m = doc.arena.nodes@;
    let n = after.arena.nodes@;
    let id = NodeId(doc.arena.next_id);
    &&& sound(after) && after.blocks@ == doc.blocks@
    &&& after.arena.next_id == doc.arena.next_id + 1
    &&& !m.contains_key(id.0) && n.dom() == m.dom().insert(id.0)
    &&& n[id.0].id == id && n[id.0].parent == Some(block)
    &&& n[id.0].kind == NodeKind::Text(kind::Text(body)) && n[id.0].children@.len() == 0
    &&& n.contains_key(block.0) && n[block.0].children@ == seq![id]
    &&& forall|k: u64| #[trigger] m.contains_key(k) ==> {
        &&& n.contains_key(k) && n[k].id == m[k].id && n[k].kind == m[k].kind
        &&& n[k].parent == m[k].parent
        &&& k != block.0 ==> n[k].children@ == m[k].children@
    }
}

proof fn preserve(doc: Document, copy: Document, block: NodeId, body: String, after: Document)
    requires
        target(doc, block), same_nodes(doc, copy), copy.blocks@ == doc.blocks@,
        copy.arena.next_id == doc.arena.next_id, sound(after),
        inserted(copy, after, NodeId(doc.arena.next_id), Some(block), 0, NodeKind::Text(kind::Text(body))),
    ensures added(doc, block, body, after),
{
    let m = doc.arena.nodes@;
    let c = copy.arena.nodes@;
    let n = after.arena.nodes@;
    let id = NodeId(doc.arena.next_id);
    assert(c.contains_key(block.0));
    assert(n[block.0].children@ =~= seq![id]);
    assert forall|k: u64| #[trigger] m.contains_key(k) implies {
        &&& n.contains_key(k) && n[k].id == m[k].id && n[k].kind == m[k].kind
        &&& n[k].parent == m[k].parent
        &&& k != block.0 ==> n[k].children@ == m[k].children@
    } by {
        assert(c.contains_key(k));
        if k != block.0 { assert(n[k] == c[k]); }
    }
}

// The cursor walk starts at the target block, so its depth and its
// siblings have no effect on the new leaf's block offset.
pub(crate) proof fn populated(
    doc: Document, block: NodeId, xs: Seq<Edit>, body: String, out: Option<(Document, Seq<Change>)>,
)
    requires
        target(doc, block), 0 < body@.len() <= usize::MAX,
        xs == seq![edit(doc, block, body)], outcome(doc, xs, out),
    ensures
        out.is_some(), added(doc, block, body, out.unwrap().0),
        out.unwrap().1 == seq![Change::Insert { block, offset: 0, len: body@.len() as usize }],
{
    let ss = choose|ss: Seq<Staged>| #[trigger] trace(doc, xs, ss, out);
    let copy = ss[0].document;
    let m = copy.arena.nodes@;
    let id = NodeId(doc.arena.next_id);
    assert(m.contains_key(block.0) && !m.contains_key(id.0));
    assert(permitted(copy, xs[0]));
    if out.is_none() {
        assert(ss.last() == ss[0]);
        assert(false);
    }
    assert(changed(ss[0], ss[1], xs[0]));
    let (after, log) = out.unwrap();
    preserve(doc, copy, block, body, after);
    let n = after.arena.nodes@;
    let d = choose|d: Map<u64, nat>| #[trigger] forest(n, d);
    assert(ss[1].changes@ == insertion_log(n, d, id, ss[0].changes@));
    assert(n[block.0].kind == m[block.0].kind);
    assert(edge(n, block.0, id, d));
    reveal_with_fuel(crate::ancestor::nearest, 2);
    reveal_with_fuel(crate::cursor::pending_offset, 2);
    assert(crate::traversal::advance(n, seq![block], true) =~= seq![id]);
    assert(location(n, d, id) == Some(TextBlockPosition {
        block, offset: 0, affinity: Affinity::Downstream,
    }));
    assert(log =~= seq![Change::Insert { block, offset: 0, len: body@.len() as usize }]);
}
}
