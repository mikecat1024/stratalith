use crate::{NodeId, NodeKind, node::Node, forest::{forest, edge, children},
    cursor::{atomic, pending_width, subtree_width}, kind::{block_kind, accepts_child},
    placement_invariant::{valid, allowed}, traversal::{frontier, frontier_bound, preserve, advance},
    relocate::{siblings, moved, spliced, splice}, ancestor::is_block};
use vstd::prelude::*;

verus! {
type Tree = Map<u64, Node<NodeKind>>;
type Rank = Map<u64, nat>;

pub(crate) open spec fn content(kind: NodeKind) -> bool {
    is_block(kind) || !block_kind(kind)
}

pub(crate) open spec fn unchanged(m: Tree, n: Tree) -> bool {
    forall|k: u64| #[trigger] m.contains_key(k) && content(m[k].kind) ==>
        n.contains_key(k) && n[k].kind == m[k].kind && n[k].children@ == m[k].children@
}

pub(crate) proof fn compose(m: Tree, n: Tree, t: Tree)
    requires unchanged(m, n), unchanged(n, t),
    ensures unchanged(m, t),
{
    assert forall|k: u64| #[trigger] m.contains_key(k) && content(m[k].kind) implies
        t.contains_key(k) && t[k].kind == m[k].kind && t[k].children@ == m[k].children@ by {
        assert(n.contains_key(k));
    }
}

pub(crate) proof fn after_append(
    m: Tree, n: Tree, d: Rank, roots: Seq<NodeId>, result: Seq<NodeId>,
    block: NodeId, parent: NodeId, index: usize,
)
    requires forest(m, d), valid(m), m.contains_key(block.0), m.contains_key(parent.0),
        block_kind(m[block.0].kind), accepts_child(m[parent.0].kind, m[block.0].kind),
        moved(m, roots, n, result, block, Some(parent), index),
    ensures unchanged(m, n),
{
    let from = m[block.0].parent;
    let to = Some(parent);
    assert(allowed(m, d, from, m[block.0].kind));
    assert forall|k: u64| #[trigger] m.contains_key(k) && content(m[k].kind) implies
        n.contains_key(k) && n[k].kind == m[k].kind && n[k].children@ == m[k].children@ by {
        let p = Some(NodeId(k));
        assert(p != from && p != to);
        assert(n[k].parent == if k == block.0 { to } else { m[k].parent });
        let a = siblings(m, roots, p);
        let b = siblings(n, result, p);
        assert(spliced(a, b, p, from, to, block, index));
        let mid = choose|mid: Seq<NodeId>| #[trigger] splice(a, mid, b, p, from, to, block, index);
        assert(a == mid && mid == b);
    }
}
}

verus! {
// The two walks can have different fuel because wrapping adds nodes.
// Both stacks visit the same content in the same order until empty.
proof fn same_walk(
    m: Tree, n: Tree, d: Rank, e: Rank, root: NodeId,
    seen: Seq<NodeId>, stack: Seq<NodeId>, a: nat, b: nat,
)
    requires
        forest(m, d), forest(n, e), valid(m), unchanged(m, n),
        frontier(m, d, root, seen, stack), frontier(n, e, root, seen, stack),
        a + seen.len() >= m.dom().len(), b + seen.len() >= n.dom().len(),
        forall|x: NodeId| #[trigger] stack.contains(x) ==> content(m[x.0].kind),
    ensures pending_width(m, stack, a) == pending_width(n, stack, b),
    decreases a,
{
    if stack.len() > 0 {
        frontier_bound(m, d, root, seen, stack);
        frontier_bound(n, e, root, seen, stack);
        let id = stack.last();
        assert(stack.contains(id));
        assert(m[id.0].kind == n[id.0].kind);
        let expand = !atomic(m[id.0].kind);
        let next = advance(m, stack, expand);
        assert(next == advance(n, stack, expand));
        preserve(m, d, root, seen, stack, expand);
        preserve(n, e, root, seen, stack, expand);
        assert forall|x: NodeId| #[trigger] next.contains(x) implies content(m[x.0].kind) by {
            let i = next.index_of(x);
            if i < stack.len() - 1 {
                assert(stack[i] == x);
                assert(stack.contains(x));
            } else {
                assert(children(m, id.0)[next.len() - 1 - i] == x);
                assert(children(m, id.0).contains(x));
                assert(edge(m, id.0, x, d));
                assert(allowed(m, d, Some(id), m[x.0].kind));
                assert(!block_kind(m[x.0].kind));
            }
        }
        same_walk(m, n, d, e, root, seen.push(id), next, (a-1) as nat, (b-1) as nat);
    }
}

pub(crate) proof fn widths(m: Tree, n: Tree, d: Rank, e: Rank, block: NodeId)
    requires forest(m, d), forest(n, e), valid(m), unchanged(m, n),
        m.contains_key(block.0), is_block(m[block.0].kind),
    ensures n.contains_key(block.0), is_block(n[block.0].kind),
        subtree_width(m, block) == subtree_width(n, block),
{
    assert forall|x: NodeId| #[trigger] seq![block].contains(x) implies x == block by {
        assert(seq![block][seq![block].index_of(x)] == block);
    }
    same_walk(m, n, d, e, block, seq![], seq![block], m.dom().len(), n.dom().len());
}
}

use crate::{Document, TextBlockPosition, BlockSpan, ListTarget, wrap::sound};

verus! {
pub(crate) open spec fn in_bounds(doc: Document, p: TextBlockPosition) -> bool {
    let m = doc.arena.nodes@;
    &&& m.contains_key(p.block.0)
    &&& is_block(m[p.block.0].kind)
    &&& p.offset <= subtree_width(m, p.block) <= usize::MAX
}

pub(crate) proof fn preserve_positions(before: Document, after: Document)
    requires sound(before), sound(after), unchanged(before.arena.nodes@, after.arena.nodes@),
    ensures forall|p: TextBlockPosition| #[trigger] in_bounds(before, p) ==> in_bounds(after, p),
{
    let m = before.arena.nodes@;
    let n = after.arena.nodes@;
    let d = choose|d: Rank| #[trigger] forest(m, d);
    let e = choose|e: Rank| #[trigger] forest(n, e);
    assert forall|p: TextBlockPosition| #[trigger] in_bounds(before, p) implies in_bounds(after, p) by {
        widths(m, n, d, e, p.block);
    }
}

// The stage may contain any finite number of content-preserving steps.
// Selection orientation is represented by keeping each endpoint intact.
proof fn chain(docs: Seq<Document>, i: int, p: TextBlockPosition)
    requires
        0 <= i < docs.len(), in_bounds(docs[0], p),
        forall|j: int| 0 <= j < docs.len() ==> #[trigger] sound(docs[j]),
        forall|j: int| 0 <= j < docs.len()-1 ==>
            unchanged((#[trigger] docs[j]).arena.nodes@, docs[j+1].arena.nodes@),
    ensures in_bounds(docs[i], p),
    decreases i,
{
    if i > 0 {
        chain(docs, i-1, p);
        preserve_positions(docs[i-1], docs[i]);
    }
}

}

use crate::{Edit, tree::Staged, stage::{prefix, completed}};

verus! {
pub(crate) open spec fn clean(s: Staged) -> bool {
    sound(s.document) && s.changes@.len() == 0 && s.removed_blocks.bounded(0)
        && s.removed_blocks.snapshots@.len() == 0
}

pub(crate) open spec fn only_wrap(e: Edit) -> bool {
    e is WrapInQuote || e is WrapInList
}

pub(crate) open spec fn retained_kinds(a: Document, b: Document) -> bool {
    let m = a.arena.nodes@;
    let n = b.arena.nodes@;
    forall|k: u64| #[trigger] m.contains_key(k) ==> n.contains_key(k) && n[k].kind == m[k].kind
}

pub(crate) open spec fn eligible(doc: Document, e: Edit) -> bool {
    let m = doc.arena.nodes@;
    let block = match e {
        Edit::WrapInQuote(b) => b,
        Edit::WrapInList { block, .. } => block,
        _ => arbitrary(),
    };
    &&& m.contains_key(block.0)
    &&& crate::wrap::inline_block(m[block.0].kind)
    &&& match e {
        Edit::WrapInList { list: ListTarget::Existing(l), .. } =>
            m.contains_key(l.0) && m[l.0].kind is List,
        _ => true,
    }
}

pub(crate) open spec fn cost(e: Edit) -> nat {
    if matches!(e, Edit::WrapInList { list: ListTarget::New(_), .. }) { 2 } else { 1 }
}

spec fn budget(es: Seq<Edit>, i: int) -> nat
    decreases i,
{
    if i <= 0 { 0 } else { budget(es, i-1) + cost(es[i-1]) }
}

proof fn monotone(es: Seq<Edit>, i: int, j: int)
    requires 0 <= i <= j <= es.len(),
    ensures budget(es, i) <= budget(es, j),
    decreases j,
{
    if i < j { monotone(es, i, j-1); }
}

proof fn path(start: Staged, es: Seq<Edit>, states: Seq<Staged>, i: int)
    requires clean(start), prefix(start, es, Staged::apply_wrap, states),
        0 <= i < states.len(),
        forall|j: int| 0 <= j < es.len() ==> only_wrap(#[trigger] es[j]),
        start.document.arena.next_id + budget(es, es.len() as int) <= u64::MAX,
    ensures clean(states[i]), retained_kinds(start.document, states[i].document),
        states[i].document.arena.next_id == start.document.arena.next_id + budget(es, i),
        forall|p: TextBlockPosition| #[trigger] in_bounds(start.document, p)
            ==> in_bounds(states[i].document, p),
    decreases i,
{
    if i > 0 {
        path(start, es, states, i-1);
        monotone(es, i, es.len() as int);
        let apply = Staged::apply_wrap;
        assert(apply.requires((states[i-1], es[i-1])));
        assert(apply.ensures((states[i-1], es[i-1]), Ok(states[i])));
    }
}

fn wrap_and_commit(
    doc: &mut Document, selection: &mut BlockSpan, edits: Vec<Edit>,
) -> (success: bool)
    requires
        sound(*old(doc)),
        forall|i: int| 0 <= i < edits.len() ==> only_wrap(#[trigger] edits@[i]),
        old(doc).arena.next_id + budget(edits@, edits.len() as int) <= u64::MAX,
        in_bounds(*old(doc), old(selection).anchor), in_bounds(*old(doc), old(selection).focus),
    ensures
        *final(selection) == *old(selection),
        in_bounds(*final(doc), final(selection).anchor), in_bounds(*final(doc), final(selection).focus),
        (forall|i: int| 0 <= i < edits.len() ==> eligible(*old(doc), #[trigger] edits@[i])) ==> success,
        !success ==> *final(doc) == *old(doc),
        success ==> sound(*final(doc)) && final(doc).arena.next_id ==
            old(doc).arena.next_id + budget(edits@, edits.len() as int),
{
    let initial = doc.begin_stage();
    let apply = Staged::apply_wrap;
    let finish = Staged::finish;
    proof {
        assert forall|states: Seq<Staged>| #[trigger] prefix(initial, edits@, apply, states) implies
            if states.len() - 1 < edits.len() {
                apply.requires((states.last(), edits@[states.len() - 1]))
            } else { finish.requires((states.last(),)) } by {
            let i = states.len()-1;
            path(initial, edits@, states, i);
            if i < edits.len() {
                monotone(edits@, i+1, edits.len() as int);
                assert(budget(edits@, i+1) == budget(edits@, i) + cost(edits@[i]));
            }
        }
    }
    let output = crate::stage::run(initial, edits, apply, finish);
    let Ok((staged, changes)) = output else {
        proof {
            let states = choose|states: Seq<Staged>| #[trigger] completed(initial, edits@, apply, finish, states, output);
            let i = states.len()-1;
            path(initial, edits@, states, i);
            monotone(edits@, i+1, edits.len() as int);
            assert(budget(edits@, i+1) == budget(edits@, i) + cost(edits@[i]));
            assert(apply.requires((states.last(), edits@[i])));
            assert(!eligible(states.last().document, edits@[i]));
            assert(retained_kinds(*doc, initial.document));
            assert(!eligible(*doc, edits@[i]));
        }
        return false
    };
    proof {
        let states = choose|states: Seq<Staged>| #[trigger] completed(initial, edits@, apply, finish, states, output);
        path(initial, edits@, states, states.len()-1);
        assert(finish.ensures((states.last(),), (staged, changes)));
        assert(changes@.len() == 0);
        assert(in_bounds(initial.document, selection.anchor));
        assert(in_bounds(initial.document, selection.focus));
        assert(in_bounds(staged, selection.anchor));
        assert(in_bounds(staged, selection.focus));
    }
    let result = crate::commit::commit(doc, Some(selection), staged, changes.as_slice());
    proof { assert(result.is_ok()); }
    true
}
}
