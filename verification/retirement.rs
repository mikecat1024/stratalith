use crate::{BlockSpan, Document, Edit, NodeId, NodeKind, kind};
use crate::dispatch::Transaction;
use crate::forest::{edge, exact_cut, forest, subtree_cut, under};
use crate::identity::{permitted, retired};
use crate::offset::measurable;
use crate::wrap::{EditHandler, sound};
use vstd::prelude::*;

verus! {
pub(crate) open spec fn inserts(edits: Seq<Edit>, id: NodeId) -> bool {
    exists|i: int| 0 <= i < edits.len() &&
        (#[trigger] edits[i] matches Edit::InsertNode { id: supplied, .. } && supplied == id)
}

// The old node may have been removed by an earlier subtree deletion.
// Only absence and a nondecreasing allocator matter in the later revision.
pub(crate) fn reject<H: EditHandler>(
    doc: &mut Document, edits: Vec<Edit>, selection: Option<&mut BlockSpan>, preview: bool,
    Ghost(before): Ghost<Document>, Ghost(id): Ghost<NodeId>,
) -> (r: Result<(), H::Error>)
    requires
        before.arena.indexed(), before.arena.nodes@.contains_key(id.0),
        sound(*old(doc)), old(doc).arena.next_id >= before.arena.next_id,
        !old(doc).arena.nodes@.contains_key(id.0), inserts(edits@, id),
    ensures
        !permitted(*old(doc), edits@), r.is_err(), *final(doc) == *old(doc),
        match selection { Some(span) => *final(span) == *span, None => true },
{
    proof {
        let i = choose|i: int| 0 <= i < edits@.len() &&
            (#[trigger] edits@[i] matches Edit::InsertNode { id: supplied, .. } && supplied == id);
        assert(id.0 < before.arena.next_id);
        assert(retired(*doc, edits@[i]) == Some(id));
        assert(!permitted(*doc, edits@));
    }
    let tx = Transaction { edits };
    if preview {
        tx.stage_with::<H>(doc)?;
    } else {
        tx.apply_with::<H>(doc, selection)?;
    }
    Ok(())
}

// Choose any live node in the original subtree, including its root. The
// failed transaction preserves the exact document produced by the removal.
pub(crate) fn after_removal<H: EditHandler>(
    doc: &mut Document, root: NodeId, edits: Vec<Edit>, selection: Option<&mut BlockSpan>,
    preview: bool, Ghost(depth): Ghost<Map<u64, nat>>, Ghost(id): Ghost<NodeId>,
) -> (out: (Ghost<Document>, Result<(), H::Error>))
    requires
        sound(*old(doc)), old(doc).arena.nodes@.contains_key(root.0),
        measurable(old(doc).arena.nodes@, depth, root),
        old(doc).arena.nodes@.contains_key(id.0),
        under(old(doc).arena.nodes@, root, id, depth[id.0]), inserts(edits@, id),
    ensures
        sound(*final(doc)), final(doc).arena.next_id == old(doc).arena.next_id,
        subtree_cut(old(doc).arena.nodes@, final(doc).arena.nodes@, root),
        !final(doc).arena.nodes@.contains_key(id.0), id.0 < final(doc).arena.next_id,
        !permitted(*final(doc), edits@), out.1.is_err(), *final(doc) == out.0@,
        match selection { Some(span) => *final(span) == *span, None => true },
{
    let ghost before = *doc;
    let removed = doc.remove_with_changes(root, &mut Vec::new());
    let ghost cut = *doc;
    proof {
        assert(removed);
        exact_cut(before.arena.nodes@, cut.arena.nodes@, depth, root, id, depth[id.0]);
        assert(sound(cut));
    }
    let reply = reject::<H>(doc, edits, selection, preview, Ghost(before), Ghost(id));
    (Ghost(cut), reply)
}

// Removing a quote also retires its paragraph. Recreating the paragraph
// at the root would otherwise be a valid placement.
fn descendant<H: EditHandler>(preview: bool, selection: Option<&mut BlockSpan>)
    ensures match selection { Some(span) => *final(span) == *span, None => true },
{
    let mut doc = crate::tree::empty();
    let quote = doc.insert_fresh(None, 0, NodeKind::BlockQuote(kind::BlockQuote)).unwrap();
    let ghost first = doc.arena.nodes@;
    let ghost rank = choose|d: Map<u64, nat>| #[trigger] forest(first, d);
    assert(forest(first, rank));
    let id = doc.insert_fresh(Some(quote), 0, NodeKind::Paragraph(kind::Paragraph)).unwrap();
    let edits = vec![Edit::InsertNode {
        id, parent: None, index: 0, kind: NodeKind::Paragraph(kind::Paragraph),
    }];
    let ghost m = doc.arena.nodes@;
    let ghost d = choose|d: Map<u64, nat>| #[trigger] forest(m, d);
    proof {
        assert(forest(m, d));
        assert(edge(m, quote.0, id, d));
        assert(m[quote.0].kind == first[quote.0].kind);
        assert(m[quote.0].parent == None);
        assert(measurable(m, d, quote));
        reveal_with_fuel(under, 2);
        assert(under(m, quote, id, d[id.0]));
        assert(edits@[0] is InsertNode);
        assert(inserts(edits@, id));
    }
    let (_, result) = after_removal::<H>(&mut doc, quote, edits, selection, preview, Ghost(d), Ghost(id));
    assert(result.is_err() && !doc.arena.nodes@.contains_key(id.0));
}
}
