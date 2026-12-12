use crate::{Document, NodeId, NodeKind, field::word, forest::forest, kind,
    order::{Order, insert, order}, payload::record, placement::placement,
    restore_equiv::renamed, restore_model::{Plan, describes, entry, storable},
    snapshot_shape::children, wrap::sound};
use vstd::prelude::*;

verus! {
spec fn blank() -> Order {
    IMap::new(|_: Option<NodeId>| true, |_: Option<NodeId>| Seq::<NodeId>::empty())
}

spec fn witness(src: Document, raw: Seq<u8>) -> bool {
    &&& storable(src)
    &&& exists|plan: Plan| #[trigger] describes(src, plan, raw) && renamed(src, plan.ids, plan.orders.last())
}

proof fn show(src: Document, plan: Plan, raw: Seq<u8>)
    requires describes(src, plan, raw), src.arena.nodes@.dom().len() <= u32::MAX,
    ensures witness(src, raw),
{
    crate::restore_order::finish(src, plan, raw);
    let m = src.arena.nodes@;
    assert forall|k: u64| #[trigger] m.contains_key(k) implies
        m[k].children@.len() <= u32::MAX && crate::layout::fits(m[k].kind) by {
        let j = plan.ids.index_of(NodeId(k));
        assert(plan.ids[j] == NodeId(k));
        assert(entry(src, plan, j));
    }
    assert(storable(src));
}

fn empty() -> (doc: Document)
    ensures witness(doc, seq![0u8, 0, 0, 0]), sound(doc),
        doc.blocks@.len() == 0, doc.arena.next_id == 0, doc.arena.nodes@ == Map::empty(),
        order(doc) == blank(),
{
    let doc = crate::tree::empty();
    proof {
        assert(forest(doc.arena.nodes@, Map::empty()));
        crate::restore_advance::base(doc, seq![], doc);
        let plan = Plan {
            ids: seq![], orders: seq![blank()], todo: seq![children(None, 0)], body: seq![seq![]],
        };
        let raw = seq![0u8, 0, 0, 0];
        assert(word(0) + plan.body[0] =~= raw);
        show(doc, plan, raw);
    }
    doc
}

fn paragraph() -> (doc: Document)
    ensures witness(doc, seq![1u8, 0, 0, 0, 0, 0, 0, 0, 0]),
        sound(doc), doc.arena.next_id == 1, doc.arena.nodes@.dom() == set![0u64],
        doc.arena.nodes@[0].kind == NodeKind::Paragraph(kind::Paragraph),
        doc.arena.nodes@[0].parent == None, doc.arena.nodes@[0].children@.len() == 0,
        order(doc) == insert(blank(), None, 0, NodeId(0)),
{
    let mut doc = empty();
    let ghost before = doc;
    let para = NodeKind::Paragraph(kind::Paragraph);
    let ghost k = para;
    let r = doc.insert_fresh(None, 0, para);
    proof {
        let d = choose|d: Map<u64, nat>| #[trigger] forest(before.arena.nodes@, d);
        assert(placement(before, d, None, 0, k) == Ok(()));
        assert(r == Ok(NodeId(0)));
        let plan = Plan {
            ids: seq![NodeId(0)],
            orders: seq![blank(), order(doc)],
            todo: seq![children(None, 1), seq![]],
            body: seq![record(k, 0, seq![]), seq![]],
        };
        let raw = seq![1u8, 0, 0, 0, 0, 0, 0, 0, 0];
        assert(word(1) + plan.body[0] =~= raw);
        assert(order(doc)[None] =~= plan.ids);
        assert(doc.arena.nodes@.dom() =~= set![0u64]);
        assert forall|key: u64| #[trigger] doc.arena.nodes@.contains_key(key)
            == plan.ids.contains(NodeId(key)) by {
            assert(plan.ids.contains(NodeId(key)) == (key == 0));
        }
        assert(children(Some(NodeId(0)), 0) + plan.todo[0].skip(1) =~= plan.todo[1]);
        assert(entry(doc, plan, 0));
        show(doc, plan, raw);
    }
    doc
}
}

use vstd::utf8::{encode_utf8, encode_utf8_push};

verus! {
spec fn scalar_bytes(c: char) -> Seq<u8> {
    let utf8 = encode_utf8(seq![c]);
    word(1) + seq![0u8] + word(1) + seq![9u8] + word(utf8.len() as u32) + utf8 + word(0)
}

fn with_text(c: char) -> (doc: Document)
    ensures witness(doc, scalar_bytes(c)),
{
    let mut doc = paragraph();
    let ghost before = doc;
    let mut text = String::new();
    text.push(c);
    let leaf = NodeKind::Text(kind::Text(text));
    let ghost k = leaf;
    let r = doc.insert_fresh(Some(NodeId(0)), 0, leaf);
    proof {
        let root = NodeId(0);
        let child = NodeId(1);
        let d = choose|d: Map<u64, nat>| #[trigger] forest(before.arena.nodes@, d);
        assert(before.arena.nodes@.contains_key(0));
        assert(placement(before, d, Some(root), 0, k) == Ok(()));
        assert(r == Ok(child));
        encode_utf8_push(seq![], c);
        assert(text@ =~= seq![c]);
        assert(encode_utf8(text@).len() <= 4);
        let tail = record(k, 0, seq![]);
        let plan = Plan {
            ids: seq![root, child],
            orders: seq![blank(), order(before), order(doc)],
            todo: seq![children(None, 1), children(Some(root), 1), seq![]],
            body: seq![record(NodeKind::Paragraph(kind::Paragraph), 1, tail), tail, seq![]],
        };
        assert(order(doc)[None] =~= seq![root]);
        assert(order(doc)[Some(root)] =~= seq![child]);
        assert(doc.arena.nodes@[0].kind == NodeKind::Paragraph(kind::Paragraph));
        assert forall|key: u64| #[trigger] doc.arena.nodes@.contains_key(key)
            == plan.ids.contains(NodeId(key)) by {
            assert(plan.ids.contains(NodeId(key)) == (key == 0 || key == 1));
        }
        assert(children(Some(root), 1) + plan.todo[0].skip(1) =~= plan.todo[1]);
        assert(children(Some(child), 0) + plan.todo[1].skip(1) =~= plan.todo[2]);
        assert(entry(doc, plan, 0));
        assert(entry(doc, plan, 1));
        assert(word(1) + plan.body[0] =~= scalar_bytes(c));
        assert(doc.arena.nodes@.dom() =~= set![0u64, 1u64]);
        show(doc, plan, scalar_bytes(c));
    }
    doc
}
}
