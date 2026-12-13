use super::{id::NodeId, node::Node, store::Store, walk::{self, WalkStep}};
use crate::kind::{CursorKind, NodeKind, classify_cursor};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// A node visited by [`crate::TextBlock::cursor_walk`].
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
pub struct CursorNode<'doc> {
    pub(super) id: NodeId,
    pub(super) kind: CursorKind<'doc>,
}

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
pub(super) enum Walk<'doc> {
    EnterContainer(NodeId),
    Node(CursorNode<'doc>),
}

#[cfg(verus_keep_ghost)]
verus! {
pub(super) open spec fn atomic(kind: NodeKind) -> bool {
    match kind {
        NodeKind::Text(_) | NodeKind::Code(_) | NodeKind::CodeBlock(_)
        | NodeKind::SoftBreak(_) | NodeKind::HardBreak(_) | NodeKind::InlineHtml(_)
        | NodeKind::Image(_) => true,
        _ => false,
    }
}

pub(super) open spec fn node_width(kind: NodeKind) -> nat {
    match kind {
        NodeKind::Text(t) => t.0@.len(),
        NodeKind::Code(c) => c.0@.len(),
        NodeKind::CodeBlock(b) => b.code@.len(),
        _ => if atomic(kind) { 1 } else { 0 },
    }
}

pub(super) open spec fn width(visit: Walk) -> nat {
    match visit {
        Walk::EnterContainer(_) => 0,
        Walk::Node(node) => crate::kind::units(node.kind),
    }
}

pub(super) open spec fn identity(visit: Walk) -> NodeId {
    match visit {
        Walk::EnterContainer(id) => id,
        Walk::Node(node) => node.id,
    }
}
}

// A text node inside an image also qualifies. The walk skips that subtree.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.is_some() == atomic(node.kind), r.is_some() ==> r.unwrap().id == node.id,
        r.is_some() ==> crate::kind::units(r.unwrap().kind) == node_width(node.kind),
))]
pub(super) fn from_node<'doc>(node: &'doc Node<NodeKind>) -> Option<CursorNode<'doc>> {
    match classify_cursor(&node.kind) {
        Ok(kind) => Some(CursorNode { id: node.id, kind }),
        Err(_) => None,
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures match r {
        WalkStep::Descend(item) => !atomic(node.kind) && item == Walk::EnterContainer(node.id),
        WalkStep::SkipChildren(item) => atomic(node.kind) && identity(item) == node.id
            && item is Node && width(item) == node_width(node.kind),
    },
))]
pub(super) fn step<'doc>(node: &'doc Node<NodeKind>) -> WalkStep<Walk<'doc>> {
    match from_node(node) {
        Some(cursor) => WalkStep::SkipChildren(Walk::Node(cursor)),
        None => WalkStep::Descend(Walk::EnterContainer(node.id)),
    }
}

impl Walk<'_> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == identity(*self)))]
    pub(super) fn id(&self) -> NodeId {
        match self {
            Self::EnterContainer(id) => *id,
            Self::Node(node) => node.id,
        }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.0 == identity(visit), r.1 == width(visit),
))]
pub(super) fn measure(visit: Walk<'_>) -> (NodeId, usize) {
    let len = match &visit {
        Walk::Node(node) => crate::kind::measure(&node.kind),
        Walk::EnterContainer(_) => 0,
    };
    (visit.id(), len)
}

#[cfg(verus_keep_ghost)]
use crate::{forest::forest, traversal::{advance, extend, follows, top_live}};

#[cfg(verus_keep_ghost)]
verus! {
pub(super) open spec fn pending_width(
    m: Map<u64, Node<NodeKind>>, stack: Seq<NodeId>, fuel: nat,
) -> nat
    decreases fuel,
{
    if stack.len() == 0 || fuel == 0 { 0 }
    else {
        let kind = m[stack.last().0].kind;
        node_width(kind) + pending_width(m, advance(m, stack, !atomic(kind)), (fuel - 1) as nat)
    }
}

pub(super) open spec fn visited_width(m: Map<u64, Node<NodeKind>>, seen: Seq<NodeId>) -> nat
    decreases seen.len(),
{
    if seen.len() == 0 { 0 }
    else { visited_width(m, seen.drop_last()) + node_width(m[seen.last().0].kind) }
}

pub(super) open spec fn finished(
    m: Map<u64, Node<NodeKind>>, root: NodeId, total: usize,
    seen: Seq<NodeId>, stacks: Seq<Seq<NodeId>>, choices: Seq<bool>,
) -> bool {
    &&& follows(m, root, seen, stacks, choices)
    &&& stacks.last().len() == 0
    &&& seen.no_duplicates()
    &&& seen.len() > 0 && seen[0] == root
    &&& forall|x: NodeId| #[trigger] seen.contains(x) == (x == root ||
        exists|i: int| 0 <= i < seen.len() && #[trigger] choices[i]
            && crate::forest::children(m, seen[i].0).contains(x))
    &&& seen.len() <= m.dom().len()
    &&& total == visited_width(m, seen)
    &&& forall|i: int| 0 <= i < seen.len() ==>
        #[trigger] choices[i] == !atomic(m[seen[i].0].kind)
}

pub(super) open spec fn pending_offset(
    m: Map<u64, Node<NodeKind>>, stack: Seq<NodeId>, fuel: nat, target: Option<NodeId>, base: nat,
) -> Option<nat>
    decreases fuel,
{
    if stack.len() == 0 || fuel == 0 { None }
    else if target == Some(stack.last()) { Some(base) }
    else {
        let kind = m[stack.last().0].kind;
        pending_offset(m, advance(m, stack, !atomic(kind)), (fuel - 1) as nat,
            target, base + node_width(kind))
    }
}

pub(super) open spec fn lookup(
    m: Map<u64, Node<NodeKind>>, root: NodeId, target: Option<NodeId>,
) -> Option<nat> {
    pending_offset(m, seq![root], m.dom().len(), target, 0)
}

pub(super) open spec fn before_target(
    m: Map<u64, Node<NodeKind>>, root: NodeId, target: NodeId, offset: usize,
    seen: Seq<NodeId>, stacks: Seq<Seq<NodeId>>, choices: Seq<bool>,
) -> bool {
    &&& follows(m, root, seen, stacks, choices)
    &&& seen.no_duplicates() && !seen.contains(target)
    &&& stacks.last().len() > 0 && stacks.last().last() == target
    &&& offset == visited_width(m, seen)
    &&& forall|i: int| 0 <= i < seen.len() ==>
        #[trigger] choices[i] == !atomic(m[seen[i].0].kind)
}

pub(super) open spec fn subtree_width(m: Map<u64, Node<NodeKind>>, root: NodeId) -> nat {
    pending_width(m, seq![root], m.dom().len())
}

// A subtree consumes a prefix of the remaining cursor walk. The outer
// traversal bounds the number of steps even when earlier nodes used fuel.
pub(super) proof fn prefix_width(
    m: Map<u64, Node<NodeKind>>, d: Map<u64, nat>, root: NodeId,
    seen: Seq<NodeId>, stacks: Seq<Seq<NodeId>>, choices: Seq<bool>,
    rest: Seq<NodeId>, local: Seq<NodeId>, fuel: nat,
)
    requires
        crate::forest::forest(m, d), m.contains_key(root.0),
        follows(m, root, seen, stacks, choices), stacks.last() == rest + local,
    ensures
        pending_width(m, local, fuel) <= pending_width(m, stacks.last(),
            (m.dom().len() - seen.len()) as nat),
    decreases fuel,
{
    if local.len() > 0 && fuel > 0 {
        let stack = stacks.last();
        assert(stack.last() == local.last());
        top_live(m, d, root, seen, stacks, choices);
        let expand = !atomic(m[stack.last().0].kind);
        let next = advance(m, stack, expand);
        let tail = advance(m, local, expand);
        assert(stack.drop_last() =~= rest + local.drop_last());
        assert(next =~= rest + tail);
        extend(m, root, seen, stacks, choices, next, expand);
        prefix_width(m, d, root, seen.push(stack.last()), stacks.push(next),
            choices.push(expand), rest, tail, (fuel - 1) as nat);
    }
}

}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        arena.indexed(), arena.nodes@.contains_key(root.0),
        exists|d: Map<u64, nat>| #[trigger] forest(arena.nodes@, d),
        subtree_width(arena.nodes@, root) <= usize::MAX,
    ensures
        r == subtree_width(arena.nodes@, root),
        exists|seen: Seq<NodeId>, stacks: Seq<Seq<NodeId>>, choices: Seq<bool>|
            #[trigger] finished(arena.nodes@, root, r, seen, stacks, choices),
))]
pub(super) fn length(arena: &Store<Node<NodeKind>>, root: NodeId) -> usize {
    scan(arena, root, None).0
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        arena.indexed(), arena.nodes@.contains_key(root.0),
        exists|d: Map<u64, nat>| #[trigger] forest(arena.nodes@, d),
        subtree_width(arena.nodes@, root) <= usize::MAX,
    ensures
        r.1 == lookup(arena.nodes@, root, target).is_some(),
        r.1 ==> target.is_some() && lookup(arena.nodes@, root, target) == Some(r.0 as nat)
            && arena.nodes@.contains_key(target.unwrap().0)
            && r.0 + node_width(arena.nodes@[target.unwrap().0].kind) <= subtree_width(arena.nodes@, root)
            && r.0 + subtree_width(arena.nodes@, target.unwrap()) <= subtree_width(arena.nodes@, root),
        r.1 ==> exists|seen: Seq<NodeId>, stacks: Seq<Seq<NodeId>>, choices: Seq<bool>|
            #[trigger] before_target(arena.nodes@, root, target.unwrap(), r.0, seen, stacks, choices),
        !r.1 ==> r.0 == subtree_width(arena.nodes@, root),
        !r.1 ==> exists|seen: Seq<NodeId>, stacks: Seq<Seq<NodeId>>, choices: Seq<bool>|
            #[trigger] finished(arena.nodes@, root, r.0, seen, stacks, choices)
            && (target.is_some() ==> !seen.contains(target.unwrap())),
))]
pub(super) fn scan(
    arena: &Store<Node<NodeKind>>,
    root: NodeId,
    target: Option<NodeId>,
) -> (usize, bool) {
    #[cfg(verus_keep_ghost)]
    proof! { reveal(exhausted); }
    scan_until(arena, root, target, None)
}

#[cfg(verus_keep_ghost)]
verus! {
#[verifier::opaque]
pub(super) open spec fn exhausted(
    m: Map<u64, Node<NodeKind>>, root: NodeId, total: usize, target: Option<NodeId>,
) -> bool {
    exists|ids: Seq<NodeId>, path: Seq<Seq<NodeId>>, steps: Seq<bool>|
        #[trigger] finished(m, root, total, ids, path, steps)
            && (target.is_some() ==> !ids.contains(target.unwrap()))
}

proof fn completed_scan(
    m: Map<u64, Node<NodeKind>>, root: NodeId, total: usize, target: Option<NodeId>,
    seen: Seq<NodeId>, stacks: Seq<Seq<NodeId>>, choices: Seq<bool>,
)
    requires finished(m, root, total, seen, stacks, choices),
        target.is_some() ==> !seen.contains(target.unwrap()),
    ensures exhausted(m, root, total, target),
{
    reveal(exhausted);
    assert(finished(m, root, total, seen, stacks, choices));
}
}

// Bounds checks can stop as soon as the requested offset is reachable.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        limit.is_some() ==> target.is_none(),
        arena.indexed(), arena.nodes@.contains_key(root.0),
        exists|d: Map<u64, nat>| #[trigger] forest(arena.nodes@, d),
        subtree_width(arena.nodes@, root) <= usize::MAX,
    ensures
        limit.is_none() ==> r.1 == lookup(arena.nodes@, root, target).is_some(),
        r.1 ==> target.is_some() && lookup(arena.nodes@, root, target) == Some(r.0 as nat)
            && arena.nodes@.contains_key(target.unwrap().0)
            && r.0 + node_width(arena.nodes@[target.unwrap().0].kind) <= subtree_width(arena.nodes@, root)
            && r.0 + subtree_width(arena.nodes@, target.unwrap()) <= subtree_width(arena.nodes@, root),
        r.1 ==> exists|seen: Seq<NodeId>, stacks: Seq<Seq<NodeId>>, choices: Seq<bool>|
            #[trigger] before_target(arena.nodes@, root, target.unwrap(), r.0, seen, stacks, choices),
        !r.1 ==> r.0 <= subtree_width(arena.nodes@, root),
        !r.1 && r.0 < subtree_width(arena.nodes@, root) ==> limit.is_some() && r.0 >= limit.unwrap(),
        !r.1 && limit.is_none() ==> exhausted(arena.nodes@, root, r.0, target),
))]
pub(super) fn scan_until(
    arena: &Store<Node<NodeKind>>,
    root: NodeId,
    target: Option<NodeId>,
    limit: Option<usize>,
) -> (usize, bool) {
    let mut stack = Vec::new();
    stack.push(root);
    let mut total = 0usize;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost m = arena.nodes@;
        let ghost d = choose|d: Map<u64, nat>| #[trigger] forest(m, d);
        let ghost mut seen = Seq::<NodeId>::empty();
        let ghost mut stacks = seq![stack@];
        let ghost mut choices = Seq::<bool>::empty();
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            arena.indexed(), arena.nodes@ == m, m.contains_key(root.0), forest(m, d),
            follows(m, root, seen, stacks, choices), stacks.last() == stack@,
            subtree_width(m, root) <= usize::MAX,
            total == visited_width(m, seen),
            target.is_some() ==> !seen.contains(target.unwrap()),
            lookup(m, root, target) == pending_offset(m, stack@,
                (m.dom().len() - seen.len()) as nat, target, total as nat),
            forall|i: int| 0 <= i < seen.len() ==>
                #[trigger] choices[i] == !atomic(m[seen[i].0].kind),
            total + pending_width(m, stack@, (m.dom().len() - seen.len()) as nat)
                == subtree_width(m, root),
        decreases m.dom().len() - seen.len(),
    ))]
    while !stack.is_empty() {
        if let Some(offset) = limit {
            if total >= offset {
                return (total, false);
            }
        }
        #[cfg(verus_keep_ghost)]
        proof! { top_live(m, d, root, seen, stacks, choices); }
        let item = walk::next(arena, &mut stack, &step).expect("nonempty cursor stack");
        if let Some(id) = target {
            if item.id() == id {
                #[cfg(verus_keep_ghost)]
                proof! {
                    crate::traversal::unique(m, d, root, seen, stacks, choices);
                    assert(before_target(m, root, id, total, seen, stacks, choices));
                    assert(stacks.last() =~= stacks.last().drop_last() + seq![id]);
                    prefix_width(m, d, root, seen, stacks, choices,
                        stacks.last().drop_last(), seq![id], m.dom().len());
                }
                return (total, true);
            }
        }
        let (_, len) = measure(item);
        #[cfg(verus_keep_ghost)]
        proof! {
            let id = stacks.last().last();
            let expand = !atomic(m[id.0].kind);
            assert(stack@ == advance(m, stacks.last(), expand));
            assert(len == node_width(m[id.0].kind));
            extend(m, root, seen, stacks, choices, stack@, expand);
            assert(seen.push(id).drop_last() =~= seen);
            assert forall|i: int| 0 <= i < seen.push(id).len() implies
                #[trigger] choices.push(expand)[i] == !atomic(m[seen.push(id)[i].0].kind) by {
                if i < seen.len() { assert(choices.push(expand)[i] == choices[i]); }
            }
            assert(target != Some(id));
            if target.is_some() && seen.push(id).contains(target.unwrap()) {
                let i = seen.push(id).index_of(target.unwrap());
                assert(seen[i] == target.unwrap());
            }
            seen = seen.push(id);
            stacks = stacks.push(stack@);
            choices = choices.push(expand);
        }
        total += len;
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        crate::traversal::coverage(m, d, root, seen, stacks, choices);
        crate::traversal::remaining_bound(m, d, root, seen, stacks, choices);
        completed_scan(m, root, total, target, seen, stacks, choices);
    }
    (total, false)
}

#[cfg(verus_keep_ghost)]
verus! {
pub(super) open spec fn fragment(kind: NodeKind) -> Seq<char> {
    match kind {
        NodeKind::Text(t) => t.0@,
        NodeKind::Code(c) => c.0@,
        NodeKind::CodeBlock(b) => b.code@,
        NodeKind::SoftBreak(_) | NodeKind::HardBreak(_) => seq!['\n'],
        NodeKind::Image(_) | NodeKind::InlineHtml(_) => seq!['\u{fffc}'],
        _ => Seq::empty(),
    }
}

pub(super) open spec fn rendered(m: Map<u64, Node<NodeKind>>, seen: Seq<NodeId>) -> Seq<char>
    decreases seen.len(),
{
    if seen.len() == 0 { Seq::empty() }
    else { rendered(m, seen.drop_last()) + fragment(m[seen.last().0].kind) }
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures match r {
        WalkStep::Descend(k) => !atomic(node.kind) && *k == node.kind,
        WalkStep::SkipChildren(k) => atomic(node.kind) && *k == node.kind,
    },
))]
fn snapshot_step(node: &Node<NodeKind>) -> WalkStep<&NodeKind> {
    match from_node(node) {
        Some(_) => WalkStep::SkipChildren(&node.kind),
        None => WalkStep::Descend(&node.kind),
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(
    ensures final(text)@ == old(text)@ + fragment(*kind),
        final(text)@.len() == old(text)@.len() + node_width(*kind),
))]
fn append_fragment(text: &mut String, kind: &NodeKind) {
    match kind {
        NodeKind::Text(t) => text.push_str(&t.0),
        NodeKind::Code(c) => text.push_str(&c.0),
        NodeKind::CodeBlock(b) => text.push_str(&b.code),
        NodeKind::SoftBreak(_) | NodeKind::HardBreak(_) => text.push('\n'),
        NodeKind::Image(_) | NodeKind::InlineHtml(_) => text.push('\u{fffc}'),
        _ => {}
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        arena.indexed(), arena.nodes@.contains_key(root.0),
        exists|d: Map<u64, nat>| #[trigger] forest(arena.nodes@, d),
        subtree_width(arena.nodes@, root) <= usize::MAX,
    ensures
        r@.len() == subtree_width(arena.nodes@, root),
        exists|seen: Seq<NodeId>, stacks: Seq<Seq<NodeId>>, choices: Seq<bool>|
            #[trigger] finished(arena.nodes@, root, r@.len() as usize, seen, stacks, choices)
            && r@ == rendered(arena.nodes@, seen),
))]
pub(super) fn snapshot(arena: &Store<Node<NodeKind>>, root: NodeId) -> String {
    let mut stack = Vec::new();
    stack.push(root);
    let mut text = String::new();
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost m = arena.nodes@;
        let ghost d = choose|d: Map<u64, nat>| #[trigger] forest(m, d);
        let ghost mut seen = Seq::<NodeId>::empty();
        let ghost mut stacks = seq![stack@];
        let ghost mut choices = Seq::<bool>::empty();
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            arena.indexed(), arena.nodes@ == m, m.contains_key(root.0), forest(m, d),
            follows(m, root, seen, stacks, choices), stacks.last() == stack@,
            subtree_width(m, root) <= usize::MAX,
            text@ == rendered(m, seen), text@.len() == visited_width(m, seen),
            forall|i: int| 0 <= i < seen.len() ==>
                #[trigger] choices[i] == !atomic(m[seen[i].0].kind),
            text@.len() + pending_width(m, stack@, (m.dom().len() - seen.len()) as nat)
                == subtree_width(m, root),
        decreases m.dom().len() - seen.len(),
    ))]
    while !stack.is_empty() {
        #[cfg(verus_keep_ghost)]
        proof! { top_live(m, d, root, seen, stacks, choices); }
        let kind = walk::next(arena, &mut stack, &snapshot_step).expect("nonempty cursor stack");
        append_fragment(&mut text, kind);
        #[cfg(verus_keep_ghost)]
        proof! {
            let id = stacks.last().last();
            let expand = !atomic(m[id.0].kind);
            assert(stack@ == advance(m, stacks.last(), expand));
            extend(m, root, seen, stacks, choices, stack@, expand);
            assert(seen.push(id).drop_last() =~= seen);
            assert forall|i: int| 0 <= i < seen.push(id).len() implies
                #[trigger] choices.push(expand)[i] == !atomic(m[seen.push(id)[i].0].kind) by {
                if i < seen.len() { assert(choices.push(expand)[i] == choices[i]); }
            }
            seen = seen.push(id);
            stacks = stacks.push(stack@);
            choices = choices.push(expand);
        }
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        crate::traversal::coverage(m, d, root, seen, stacks, choices);
        crate::traversal::remaining_bound(m, d, root, seen, stacks, choices);
        assert(finished(m, root, text@.len() as usize, seen, stacks, choices));
    }
    text
}
