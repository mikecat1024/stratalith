use crate::{
    Affinity, Document, Edit, NodeId, NodeKind, TextBlockPosition,
    dispatch::{ChangeSet, Transaction}, forest::{edge, forest}, identity, kind,
    mutation::{changed, permitted}, offset::{insertion_log, location}, remap::Change,
    structural_batch::{batch, outcome, trace}, structural_width::budget,
    tree::{Staged, empty}, wrap::{EditHandler, sound},
};
use vstd::{prelude::*, utf8::encode_utf8};

verus! {
fn from_vec(edits: Vec<Edit>) -> (request: Transaction)
    ensures request.edits@ == edits@,
{
    Transaction::new(edits)
}

fn array<const N: usize>(edits: [Edit; N]) -> (request: Transaction)
    ensures request.edits@ == edits@,
{
    Transaction::new(edits)
}

fn from_array<H, const N: usize>(edits: [Edit; N]) -> (request: Transaction<H>)
    ensures request.edits@ == edits@,
{
    Transaction::<H>::collect(edits)
}

pub(crate) open spec fn paragraph(doc: Document, text: Seq<char>, log: Seq<Change>) -> bool {
    let m = doc.arena.nodes@;
    &&& sound(doc) && doc.arena.next_id == 2
    &&& doc.blocks@ == seq![NodeId(0)] && m.dom() == set![0u64, 1u64]
    &&& m[0].parent.is_none() && m[0].kind == NodeKind::Paragraph(kind::Paragraph)
    &&& m[0].children@ == seq![NodeId(1)]
    &&& m[1].parent == Some(NodeId(0)) && m[1].children@.len() == 0
    &&& m[1].kind matches NodeKind::Text(t) && t.0@ == text
    &&& log == if text.len() == 0 { seq![] } else {
        seq![Change::Insert { block: NodeId(0), offset: 0, len: text.len() as usize }]
    }
}

// The second edit needs the parent created by the first one. Check the
// resulting tree and the public change record in both execution paths.
pub(crate) fn initial<H: EditHandler>(text: String, preview: bool)
    -> (r: Result<(Document, ChangeSet), H::Error>)
    ensures text@.len() <= usize::MAX, r.is_ok(), paragraph(r.unwrap().0, text@, r.unwrap().1.records()),
{
    let mut doc = empty();
    let ghost a = doc;
    let bytes = text.as_str().as_bytes().len();
    let edits = [
        Edit::InsertNode {
            id: NodeId(0), parent: None, index: 0, kind: NodeKind::Paragraph(kind::Paragraph),
        },
        Edit::InsertNode {
            id: NodeId(1), parent: Some(NodeId(0)), index: 0, kind: NodeKind::Text(kind::Text(text)),
        },
    ];
    let ghost xs = edits@;
    let request = from_array::<H, 2>(edits);
    proof {
        reveal_with_fuel(budget, 3);
        assert(forest(a.arena.nodes@, Map::empty()));
        crate::typing::scalar_bound(text@);
        assert(bytes == encode_utf8(text@).len());
        assert(budget(xs, 0) == text@.len());
        assert(identity::permitted(a, xs));
        assert(batch(a, xs));
    }
    let result = if preview {
        request.stage(&doc)
    } else {
        match request.apply(&mut doc, None) {
            Ok(cs) => Ok((doc, cs)),
            Err(e) => Err(e),
        }
    };
    proof {
        let out = if result.is_ok() { Some((result.unwrap().0, result.unwrap().1.records())) }
            else { None };
        assert(outcome(a, xs, out));
        let s = choose|s: Seq<Staged>| #[trigger] trace(a, xs, s, out);
        assert(!s[0].document.arena.nodes@.contains_key(0));
        assert(permitted(s[0].document, xs[0]));
        assert(changed(s[0], s[1], xs[0]));
        let m = s[1].document.arena.nodes@;
        assert(m.contains_key(0) && !m.contains_key(1));
        assert(permitted(s[1].document, xs[1]));
        assert(changed(s[1], s[2], xs[1]));
        assert(result.is_ok());
        let (b, log) = out.unwrap();
        let n = b.arena.nodes@;
        assert(n.contains_key(0) && n.contains_key(1));
        assert(n.dom() =~= set![0u64, 1u64]);
        assert(b.blocks@ =~= seq![NodeId(0)]);
        assert(n[0].children@ =~= seq![NodeId(1)]);
        let d = choose|d: Map<u64, nat>| #[trigger] forest(m, d);
        let e = choose|e: Map<u64, nat>| #[trigger] forest(n, e);
        assert(s[1].changes@ == insertion_log(m, d, NodeId(0), s[0].changes@));
        assert(s[2].changes@ == insertion_log(n, e, NodeId(1), s[1].changes@));
        assert(edge(n, 0, NodeId(1), e));
        reveal_with_fuel(crate::ancestor::nearest, 2);
        reveal_with_fuel(crate::cursor::pending_offset, 2);
        assert(crate::traversal::advance(n, seq![NodeId(0)], true) =~= seq![NodeId(1)]);
        assert(location(n, e, NodeId(1)) == Some(TextBlockPosition {
            block: NodeId(0), offset: 0, affinity: Affinity::Downstream,
        }));
        if text@.len() == 0 {
            assert(log =~= seq![]);
        } else {
            assert(log =~= seq![Change::Insert {
                block: NodeId(0), offset: 0, len: text@.len() as usize,
            }]);
        }
    }
    result
}

pub(crate) proof fn selectable(doc: Document, text: Seq<char>, log: Seq<Change>, p: TextBlockPosition)
    requires
        paragraph(doc, text, log), p.block == NodeId(0),
        p.offset <= text.len(), text.len() <= usize::MAX,
    ensures
        crate::wrapping::in_bounds(doc, p),
        crate::plain::plain(doc, NodeId(0)),
        !crate::plain::inline_code(doc, NodeId(0)),
        crate::plain::content(doc, NodeId(0)) == text,
{
    let m = doc.arena.nodes@;
    assert(m.dom().len() == 2);
    assert(crate::traversal::advance(m, seq![NodeId(0)], true) =~= seq![NodeId(1)]);
    reveal_with_fuel(crate::cursor::pending_width, 3);
    assert(crate::cursor::subtree_width(m, NodeId(0)) == text.len());
}
}
