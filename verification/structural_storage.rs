use crate::{
    Document, Edit, NodeId, forest::{children, edge, forest}, layout, mutation::changed, reader,
    remap::Change, restore_model::storable, structural_batch::{batch, outcome, trace},
    trace::{keys, live_bound}, tree::{Staged, same_nodes}, wrap::sound,
};
use vstd::prelude::*;

verus! {
pub(crate) open spec fn fields(xs: Seq<Edit>) -> bool {
    forall|i: int| 0 <= i < xs.len() ==> match #[trigger] xs[i] {
        Edit::InsertNode { kind, .. } => layout::fits(kind),
        Edit::ReplaceNodeText { text, .. } => reader::fits(Some(text@)),
        _ => true,
    }
}

// Count every proposed insertion, including moves. This upper bound
// needs no credit for removals and is independent of local ID values.
pub(crate) open spec fn slots(xs: Seq<Edit>, i: int) -> nat
    decreases xs.len() - i,
{
    if 0 <= i < xs.len() {
        (if xs[i] is InsertNode { 1nat } else { 0nat }) + slots(xs, i+1)
    } else { 0 }
}

pub(crate) open spec fn room(d: Document, count: nat) -> bool {
    storable(d) && d.arena.nodes@.dom().len() + count <= u32::MAX
}

// Both root and child counts fit whenever the total node count fits.
// Every entry in a sibling list refers to a distinct live node.
proof fn links(ids: Seq<NodeId>, live: Set<u64>)
    requires ids.no_duplicates(), forall|x: NodeId| #[trigger] ids.contains(x) ==> live.contains(x.0),
    ensures ids.len() <= live.len(),
{
    let ks = keys(ids);
    assert forall|k: u64| #[trigger] ks.to_set().contains(k) implies live.contains(k) by {
        ks.to_set_ensures();
        let i = ks.index_of(k);
        assert(ids[i].0 == k);
        assert(ids.contains(ids[i]));
    }
    live_bound(ids, live);
}

proof fn counts(d: Document)
    requires sound(d), d.arena.nodes@.dom().len() <= u32::MAX,
        forall|k: u64| #[trigger] d.arena.nodes@.contains_key(k) ==> layout::fits(d.arena.nodes@[k].kind),
    ensures storable(d),
{
    hide(layout::fits);
    let m = d.arena.nodes@;
    let rank = choose|r: Map<u64, nat>| #[trigger] forest(m, r);
    links(d.blocks@, m.dom());
    assert forall|k: u64| #[trigger] m.contains_key(k) implies
        m[k].children@.len() <= u32::MAX && layout::fits(m[k].kind) by {
        assert(children(m, k).no_duplicates());
        assert forall|x: NodeId| #[trigger] children(m, k).contains(x) implies m.dom().contains(x.0) by {
            assert(edge(m, k, x, rank));
        }
        links(children(m, k), m.dom());
    }
}

// A code block retains its language field. Only the new body needs a
// fresh UTF-8 length bound, including when the field is hidden on screen.
proof fn replacement(
    a: Document, b: Document, node: NodeId, text: String, cs: Seq<Change>,
)
    requires
        storable(a), reader::fits(Some(text@)),
        crate::trace::write_result(a, b, Edit::ReplaceNodeText { node, text }, Some(cs)),
    ensures
        b.arena.nodes@.dom() == a.arena.nodes@.dom(),
        forall|k: u64| #[trigger] b.arena.nodes@.contains_key(k) ==> layout::fits(b.arena.nodes@[k].kind),
{
    hide(reader::fits);
    let m = a.arena.nodes@;
    let n = b.arena.nodes@;
    let value = crate::text::field(n[node.0].kind).unwrap();
    assert(reader::fits(Some(value@)));
    assert(layout::fits(m[node.0].kind));
    assert(layout::fits(crate::text::written(m[node.0], value).kind));
    assert forall|k: u64| #[trigger] n.contains_key(k) implies layout::fits(n[k].kind) by {
        if k != node.0 {
            assert(m.contains_key(k));
            assert(n[k] == m[k]);
        }
    }
}

proof fn prefix(xs: Seq<Edit>, states: Seq<Staged>, i: int, rest: nat)
    requires
        0 <= i < states.len() <= xs.len() + 1, fields(xs),
        room(states[0].document, slots(xs, 0) + rest),
        forall|j: int| 0 <= j < states.len()-1 ==> changed(states[j], states[j+1], #[trigger] xs[j]),
    ensures room(states[i].document, slots(xs, i) + rest),
    decreases i,
{
    hide(layout::fits);
    if i > 0 {
        prefix(xs, states, i-1, rest);
        let a = states[i-1];
        let b = states[i];
        let m = a.document.arena.nodes@;
        let n = b.document.arena.nodes@;
        assert(changed(a, b, xs[i-1]));
        match xs[i-1] {
            Edit::InsertNode { id, kind, .. } => {
                assert(slots(xs, i-1) == 1 + slots(xs, i));
                assert(n.dom().len() == m.dom().len() + 1);
                assert(layout::fits(kind));
                assert forall|k: u64| #[trigger] n.contains_key(k) implies layout::fits(n[k].kind) by {
                    if k != id.0 { assert(m.contains_key(k)); }
                }
            },
            Edit::RemoveNode(root) => {
                assert(slots(xs, i-1) == slots(xs, i));
                vstd::set_lib::lemma_len_subset(n.dom(), m.dom());
                assert forall|k: u64| #[trigger] n.contains_key(k) implies layout::fits(n[k].kind) by {
                    assert(m.contains_key(k));
                    if m[root.0].parent == Some(NodeId(k)) {
                        assert(n[NodeId(k).0].kind == m[k].kind);
                    } else {
                        assert(n[k] == m[k]);
                    }
                }
            },
            Edit::ReplaceNodeText { node, text } => {
                assert(slots(xs, i-1) == slots(xs, i));
                assert(reader::fits(Some(text@)));
                replacement(a.document, b.document, node, text,
                    b.changes@.skip(a.changes@.len() as int));
            },
            _ => {},
        }
        counts(b.document);
    }
}

proof fn copied(a: Document, copy: Document, rest: nat)
    requires room(a, rest), sound(copy), same_nodes(a, copy), copy.blocks@ == a.blocks@,
    ensures room(copy, rest),
{
    hide(layout::fits);
    assert forall|k: u64| #[trigger] copy.arena.nodes@.contains_key(k) implies
        layout::fits(copy.arena.nodes@[k].kind) && copy.arena.nodes@[k].children@.len() <= u32::MAX by {
        assert(a.arena.nodes@.contains_key(k));
    }
}

pub(crate) proof fn single(
    a: Document, copy: Document, b: Document, e: Edit, cs: Seq<Change>, rest: nat,
)
    requires
        room(a, rest), sound(copy), sound(b), same_nodes(a, copy),
        copy.blocks@ == a.blocks@, copy.arena.next_id == a.arena.next_id,
        fields(seq![e]), crate::trace::write_result(copy, b, e, Some(cs)),
    ensures room(b, rest),
{
    hide(layout::fits);
    copied(a, copy, rest);
    assert(seq![e][0] == e);
    if let Edit::ReplaceNodeText { node, text } = e {
        replacement(copy, b, node, text, cs);
        counts(b);
    }
}

pub(crate) proof fn after(a: Document, b: Document, xs: Seq<Edit>, cs: Seq<Change>, rest: nat)
    requires batch(a, xs), fields(xs), room(a, slots(xs, 0) + rest), outcome(a, xs, Some((b, cs))),
    ensures room(b, rest),
{
    let states = choose|states: Seq<Staged>| #[trigger] trace(a, xs, states, Some((b, cs)));
    copied(a, states[0].document, slots(xs, 0) + rest);
    prefix(xs, states, xs.len() as int, rest);
    assert(slots(xs, xs.len() as int) == 0);
}
}
