use crate::{
    Document, Edit, NodeId, TextBlockPosition, ancestor::nearest,
    cursor::{atomic, lookup, node_width, pending_offset, pending_width, prefix_width, subtree_width},
    cut_width::{after_cut, ancestor_rank, ordered}, forest::{exact_cut, forest},
    mutation::{changed, ready}, offset::{deletion_log, insertion_log, location},
    pruned_log::simple, remap::{Change, admissible, common_ends, prefix, replacement_records, valid},
    removals::live_block, resolve_path, structural_width::{cost, fits, narrow},
    text::{field, recorded}, transactions::end, traversal::{self, follows},
    tree::Staged, wrap::sound, wrapping::in_bounds,
};
use vstd::prelude::*;

verus! {
type Rank = Map<u64, nat>;
type Ids = Seq<NodeId>;

// A hit in the block's cursor walk belongs to that block. The whole
// subtree fits after the hit, including when the hit is a container.
proof fn hit(
    doc: Document, d: Rank, root: NodeId, target: NodeId,
    seen: Ids, stacks: Seq<Ids>, choices: Seq<bool>, fuel: nat, base: nat, offset: nat,
)
    requires ({
        let m = doc.arena.nodes@;
        &&& sound(doc) && forest(m, d) && live_block(m, root)
        &&& follows(m, root, seen, stacks, choices)
        &&& resolve_path::belongs(doc, root, stacks.last())
        &&& fuel + seen.len() == m.dom().len()
        &&& pending_offset(m, stacks.last(), fuel, Some(target), base) == Some(offset)
    }),
    ensures ({
        let m = doc.arena.nodes@;
        &&& nearest(m, d, target) == Some(root)
        &&& offset + subtree_width(m, target) <= base + pending_width(m, stacks.last(), fuel)
    }),
    decreases fuel,
{
    let m = doc.arena.nodes@;
    let stack = stacks.last();
    let id = stack.last();
    assert(fuel > 0 && stack.len() > 0);
    resolve_path::advance(doc, root, stack);
    if id == target {
        assert(stack =~= stack.drop_last() + seq![id]);
        prefix_width(m, d, root, seen, stacks, choices, stack.drop_last(), seq![id], m.dom().len());
    } else {
        let expand = !atomic(m[id.0].kind);
        let next = traversal::advance(m, stack, expand);
        traversal::extend(m, root, seen, stacks, choices, next, expand);
        hit(doc, d, root, target, seen.push(id), stacks.push(next), choices.push(expand),
            (fuel - 1) as nat, base + node_width(m[id.0].kind), offset);
    }
}

proof fn located(doc: Document, d: Rank, root: NodeId, target: NodeId)
    requires sound(doc), forest(doc.arena.nodes@, d), live_block(doc.arena.nodes@, root),
        doc.arena.nodes@.contains_key(target.0), subtree_width(doc.arena.nodes@, root) <= usize::MAX,
    ensures ({
        let m = doc.arena.nodes@;
        let pos = location(m, d, target);
        &&& lookup(m, root, Some(target)).is_some() == (pos matches Some(at) && at.block == root)
        &&& pos matches Some(at) ==> at.block == root ==>
            at.offset + subtree_width(m, target) <= subtree_width(m, root)
    }),
{
    let m = doc.arena.nodes@;
    if let Some(offset) = lookup(m, root, Some(target)) {
        resolve_path::start(doc, root);
        hit(doc, d, root, target, seq![], seq![seq![root]], seq![], m.dom().len(), 0, offset);
    }
}

proof fn location_bound(doc: Document, d: Rank, target: NodeId)
    requires sound(doc), forest(doc.arena.nodes@, d), doc.arena.nodes@.contains_key(target.0),
        fits(doc, 0),
    ensures ({
        let m = doc.arena.nodes@;
        location(m, d, target) matches Some(p) ==>
            p.offset + subtree_width(m, target) <= subtree_width(m, p.block) <= usize::MAX
    }),
{
    let m = doc.arena.nodes@;
    if let Some(p) = location(m, d, target) {
        assert(nearest(m, d, target) == Some(p.block));
        ancestor_rank(m, d, target, p.block);
        assert(live_block(m, p.block));
        located(doc, d, p.block, target);
    }
}

// Read the same cut in either direction. An invisible target changes
// no coordinates, even if its text has positive width.
proof fn measure(full: Document, cut: Document, d: Rank, target: NodeId, root: NodeId)
    requires sound(full), sound(cut), forest(full.arena.nodes@, d),
        full.arena.nodes@.contains_key(target.0), ordered(full.arena.nodes@, cut.arena.nodes@, target),
        live_block(full.arena.nodes@, root), fits(full, 0),
    ensures ({
        let m = full.arena.nodes@;
        let n = cut.arena.nodes@;
        let at = location(m, d, target);
        let w = subtree_width(m, target);
        &&& at matches Some(p) ==> p.offset + w <= subtree_width(m, p.block) <= usize::MAX
        &&& at matches Some(p) ==> p.block != target ==> n.contains_key(p.block.0)
        &&& n.contains_key(root.0) ==> live_block(n, root)
            && subtree_width(m, root) == subtree_width(n, root)
                + if at matches Some(p) && p.block == root { w } else { 0nat }
    }),
{
    let m = full.arena.nodes@;
    let n = cut.arena.nodes@;
    location_bound(full, d, target);
    if let Some(p) = location(m, d, target) {
        assert(nearest(m, d, target) == Some(p.block));
        ancestor_rank(m, d, target, p.block);
        exact_cut(m, n, d, target, p.block, d[p.block.0]);
    }
    if n.contains_key(root.0) {
        let e = choose|e: Rank| #[trigger] forest(n, e);
        after_cut(m, n, d, e, root, target);
        located(full, d, root, target);
        assert(n[root.0].kind == m[root.0].kind);
    }
}
}

verus! {
// A replacement can contribute both a deletion and an insertion. Bound
// the deletion by the original field at its offset in the visible block.
proof fn replacement_log(
    doc: Document, d: Rank, id: NodeId, text: Seq<char>, delta: Seq<Change>,
)
    requires ({
        let m = doc.arena.nodes@;
        &&& sound(doc) && forest(m, d) && fits(doc, 0)
        &&& m.contains_key(id.0) && field(m[id.0].kind).is_some()
        &&& recorded(location(m, d, id), field(m[id.0].kind).unwrap()@, text, seq![], delta)
    }),
    ensures simple(delta),
{
    let m = doc.arena.nodes@;
    if let Some(at) = location(m, d, id) {
        location_bound(doc, d, id);
        let old = field(m[id.0].kind).unwrap()@;
        assert(m.dom().len() > 0);
        assert(old.len() == node_width(m[id.0].kind));
        assert(old.len() <= subtree_width(m, id));
        assert(at.offset + old.len() <= usize::MAX);
        let (p, s) = choose|p: usize, s: usize|
            #[trigger] common_ends(old, text, p as int, s as int)
            && delta == replacement_records(seq![], at, p,
                (old.len() - p) as usize, (text.len() - p) as usize, s);
    }
}

pub(crate) proof fn extends(a: Staged, b: Staged, e: Edit)
    requires changed(a, b, e), ready(a, cost(e)),
    ensures
        b.changes@.take(a.changes@.len() as int) == a.changes@,
        forall|i: int| a.changes@.len() <= i < b.changes@.len() ==>
            match #[trigger] b.changes@[i] {
                Change::Insert { .. } => true,
                Change::Delete { start, end, .. } => start <= end,
                _ => false,
            },
{
    let m = a.document.arena.nodes@;
    let n = b.document.arena.nodes@;
    match e {
        Edit::InsertNode { id, .. } => {
            let d = choose|d: Rank| #[trigger] forest(n, d);
            assert(b.changes@ == insertion_log(n, d, id, a.changes@));
        },
        Edit::RemoveNode(id) => {
            let d = choose|d: Rank| #[trigger] forest(m, d);
            location_bound(a.document, d, id);
            assert(b.changes@ == deletion_log(m, d, id, a.changes@));
        },
        Edit::ReplaceNodeText { node, text } => {
            let d = choose|d: Rank| #[trigger] forest(m, d);
            let start = a.changes@.len() as int;
            let delta = b.changes@.skip(start);
            assert(crate::trace::write_result(a.document, b.document, e, Some(delta)));
            narrow(a.document, cost(e), 0);
            replacement_log(a.document, d, node, text@, delta);
            assert forall|i: int| start <= i < b.changes@.len() implies
                match #[trigger] b.changes@[i] {
                    Change::Insert { .. } => true,
                    Change::Delete { start, end, .. } => start <= end,
                    _ => false,
                } by {
                assert(delta[i-start] == b.changes@[i]);
            }
        },
        _ => {},
    }
    assert(b.changes@.take(a.changes@.len() as int) =~= a.changes@);
}
}

verus! {
// Immediate changes only move positions within their original block.
// A removed block waits for finalization to choose its destination.
pub(crate) proof fn advance(a: Staged, b: Staged, e: Edit, p: TextBlockPosition)
    requires changed(a, b, e), ready(a, cost(e)), in_bounds(a.document, p),
    ensures ({
        let n = a.changes@.len() as int;
        let cs = b.changes@;
        let tail = cs.skip(n);
        let q = end(tail, p);
        &&& cs.take(n) == a.changes@
        &&& admissible(tail, p)
        &&& q.block == p.block && q.affinity == p.affinity
        &&& if live_block(b.document.arena.nodes@, p.block) { in_bounds(b.document, q) } else { q == p }
    }),
{
    extends(a, b, e);
    reveal_with_fuel(prefix, 2);
    let m = a.document.arena.nodes@;
    let n = b.document.arena.nodes@;
    let cs = b.changes@;
    let i = a.changes@.len() as int;
    let tail = cs.skip(i);
    let q = end(tail, p);
    assert(ready(a, cost(e) + 0));
    assert(ready(b, 0));
    assert(live_block(m, p.block));
    if tail.len() == 1 { assert(tail[0] == cs[i]); }
    match e {
        Edit::InsertNode { id, .. } => {
            let d = choose|d: Rank| #[trigger] forest(n, d);
            assert(n.contains_key(p.block.0));
            assert(n[p.block.0].kind == m[p.block.0].kind);
            assert(live_block(n, p.block));
            measure(b.document, a.document, d, id, p.block);
            assert(cs == insertion_log(n, d, id, a.changes@));
            if tail.len() == 1 { assert(valid(p, tail[0])); }
            assert(in_bounds(b.document, q));
        },
        Edit::RemoveNode(id) => {
            let d = choose|d: Rank| #[trigger] forest(m, d);
            measure(a.document, b.document, d, id, p.block);
            assert(cs == deletion_log(m, d, id, a.changes@));
            if tail.len() == 1 { assert(valid(p, tail[0])); }
            if live_block(n, p.block) { assert(in_bounds(b.document, q)); }
            else { assert(q == p); }
        },
        Edit::ReplaceNodeText { .. } => {
            assert(crate::mixed::maps(a.document, b.document, tail));
            assert(in_bounds(b.document, q));
            assert(live_block(n, p.block));
        },
        _ => {},
    }
}
}
