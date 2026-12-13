use crate::{
    Document, Edit, NodeId, NodeKind, dispatch::Transaction, identity, kind, mixed::origin,
    mutation::{changed, effect, permitted}, remap::Change,
    structural_batch::{batch, outcome, trace}, structural_width::{budget, fits},
    tree::Staged, wrap::{EditHandler, sound},
};
use vstd::prelude::*;

verus! {
// A single rejected edit can only fail in the initial staged copy.
proof fn single(a: Document, xs: Seq<Edit>, result: Option<(Document, Seq<Change>)>) -> (start: Staged)
    requires xs.len() == 1, outcome(a, xs, result),
    ensures
        origin(a, start), result.is_some() == permitted(start.document, xs[0]),
        result.is_some() ==> exists|cs: Seq<Change>| #[trigger] effect(
            start.document, result.unwrap().0, xs[0], start.changes@, cs),
{
    let states = choose|states: Seq<Staged>| #[trigger] trace(a, xs, states, result);
    if let Some((b, _)) = result {
        assert(changed(states[0], states[1], xs[0]));
        assert(effect(states[0].document, b, xs[0], states[0].changes@, states[1].changes@));
    } else {
        assert(states.last() == states[0]);
    }
    states[0]
}

fn paragraph<H: EditHandler>() -> (doc: Document)
    ensures
        sound(doc), fits(doc, 0), doc.arena.next_id == 1,
        doc.blocks@ == seq![NodeId(0)], doc.arena.nodes@.dom() == set![0u64],
        doc.arena.nodes@[0].id == NodeId(0),
        doc.arena.nodes@[0].kind == NodeKind::Paragraph(kind::Paragraph),
        doc.arena.nodes@[0].parent.is_none(), doc.arena.nodes@[0].children@.len() == 0,
{
    let mut doc = crate::tree::empty();
    let ghost a = doc;
    let edits = vec![Edit::InsertNode {
        id: NodeId(0), parent: None, index: 0, kind: NodeKind::Paragraph(kind::Paragraph),
    }];
    let ghost xs = edits@;
    proof {
        reveal_with_fuel(budget, 2);
        assert(crate::forest::forest(a.arena.nodes@, Map::empty()));
        assert(budget(xs, 0) == 0);
        assert(identity::permitted(a, xs));
        assert(batch(a, xs));
    }
    let result = Transaction { edits }.apply_with::<H>(&mut doc, None);
    proof {
        let out = if result.is_ok() { Some((doc, result.unwrap().records())) } else { None };
        let start = single(a, xs, out);
        assert(!start.document.arena.nodes@.contains_key(0));
        assert(permitted(start.document, xs[0]));
        assert(result.is_ok());
        assert(doc.blocks@ =~= seq![NodeId(0)]);
        assert(doc.arena.nodes@.dom() =~= set![0u64]);
        crate::structural_batch::remaining(a, doc, xs, result.unwrap().records(), 0);
    }
    doc
}

fn remove<H: EditHandler>() -> (doc: Document)
    ensures
        sound(doc), doc.arena.next_id == 1,
        doc.blocks@.len() == 0, doc.arena.nodes@ == Map::empty(),
{
    let mut doc = paragraph::<H>();
    let ghost a = doc;
    let edits = vec![Edit::RemoveNode(NodeId(0))];
    let ghost xs = edits@;
    proof {
        reveal_with_fuel(budget, 2);
        assert(budget(xs, 0) == 0);
        assert(identity::permitted(a, xs));
        assert(batch(a, xs));
    }
    let result = Transaction { edits }.apply_with::<H>(&mut doc, None);
    proof {
        let out = if result.is_ok() { Some((doc, result.unwrap().records())) } else { None };
        let start = single(a, xs, out);
        assert(start.document.arena.nodes@.contains_key(0));
        assert(permitted(start.document, xs[0]));
        assert(result.is_ok());
        assert(!doc.arena.nodes@.contains_key(0));
        assert(doc.arena.nodes@ =~= Map::empty());
    }
    doc
}
}
