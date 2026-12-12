use super::arena::{NodeArena, NodeId};
use crate::NodeKind;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {
pub(super) closed spec fn push_order(stack: Seq<NodeId>, children: Seq<NodeId>, n: int) -> Seq<NodeId>
    decreases children.len() - n
{
    if n >= children.len() { stack }
    else { push_order(stack, children, n + 1).push(children[n]) }
}

spec fn length(kind: crate::kind::InlineKind) -> Option<usize> {
    use crate::kind::InlineKind::*;
    match kind {
        Text(t) | Code(t) => Some(t@.len() as usize),
        Strong | Emphasis | Link { .. } => None,
        _ => Some(1usize),
    }
}

// A well-formed traversal visits at most one node per live arena slot.
// Images are atomic, so their alternative text is never counted.
pub(super) closed spec fn span(a: NodeArena, stack: Seq<NodeId>, fuel: int) -> Option<nat>
    decreases fuel
{
    if stack.len() == 0 { Some(0) }
    else if fuel <= 0 || a.lookup(stack.last()).is_none() { None }
    else {
        let node = a.lookup(stack.last()).unwrap();
        match node.kind {
            NodeKind::Block(_) => None,
            NodeKind::Inline(k) => match length(k) {
                None => span(a, push_order(stack.drop_last(), node.children@, 0), fuel - 1),
                Some(n) => match span(a, stack.drop_last(), fuel - 1) {
                    Some(tail) => Some((n + tail) as nat),
                    None => None,
                },
            }
        }
    }
}

// None denotes an invalid inline traversal or unrepresentable block length.
// The remaining visit budget bounds even a malformed cyclic graph.
pub(super) closed spec fn walk(a: NodeArena, stack: Seq<NodeId>, fuel: int, p: int, up: bool,
             start: int, last: (NodeId, usize)) -> Option<Result<(NodeId, usize), usize>>
    decreases fuel
{
    if start > usize::MAX { None }
    else if stack.len() == 0 {
        Some(if p == start { Ok(last) } else { Err(start as usize) })
    } else if fuel <= 0 || a.lookup(stack.last()).is_none() { None }
    else {
        let id = stack.last();
        let node = a.lookup(id).unwrap();
        match node.kind {
            NodeKind::Block(_) => None,
            NodeKind::Inline(k) => match length(k) {
                None => walk(a, push_order(stack.drop_last(), node.children@, 0), fuel - 1, p, up, start, last),
                Some(n) => {
                    if p < start + n || (p == start + n && up) {
                        Some(Ok((id, (p - start) as usize)))
                    } else {
                        walk(a, stack.drop_last(), fuel - 1, p, up, start + n, (id, n))
                    }
                },
            }
        }
    }
}

proof fn total(a: NodeArena, stack: Seq<NodeId>, fuel: int, p: int, up: bool,
               start: int, last: (NodeId, usize))
    requires
        span(a, stack, fuel).is_some(),
        0 <= start <= p,
        start + span(a, stack, fuel).unwrap() <= usize::MAX,
    ensures
        walk(a, stack, fuel, p, up, start, last).is_some(),
        walk(a, stack, fuel, p, up, start, last).unwrap().is_ok()
            == (p <= start + span(a, stack, fuel).unwrap()),
        p > start + span(a, stack, fuel).unwrap() ==>
            walk(a, stack, fuel, p, up, start, last) == Some(Err((start + span(a, stack, fuel).unwrap()) as usize)),
    decreases fuel,
{
    if stack.len() > 0 {
        let id = stack.last();
        let node = a.lookup(id).unwrap();
        if let NodeKind::Inline(k) = node.kind {
            match length(k) {
                None => total(a, push_order(stack.drop_last(), node.children@, 0), fuel - 1, p, up, start, last),
                Some(n) => {
                    if p > start + n || (p == start + n && !up) {
                        total(a, stack.drop_last(), fuel - 1, p, up, start + n, (id, n));
                    }
                },
            }
        }
    }
}

}

#[cfg_attr(verus_keep_ghost, verus_spec(
    ensures final(stack)@ == push_order(old(stack)@, children@, 0),
))]
pub(super) fn push_children(stack: &mut Vec<NodeId>, children: &[NodeId]) {
    let mut n = children.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            n <= children.len(),
            stack@ == push_order(old(stack)@, children@, n as int),
        decreases n,
    ))]
    while n > 0 {
        n -= 1;
        stack.push(children[n]);
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        span(*a, push_order(Seq::empty(), children@, 0), a.count() as int).is_some(),
        span(*a, push_order(Seq::empty(), children@, 0), a.count() as int).unwrap() <= usize::MAX,

    ensures Some(r) == walk(*a, push_order(Seq::empty(), children@, 0), a.count() as int, p as int, up, 0, (block, 0)),
        r.is_ok() == (p <= span(*a, push_order(Seq::empty(), children@, 0), a.count() as int).unwrap()),
        r.is_err() ==> r.unwrap_err() == span(*a, push_order(Seq::empty(), children@, 0), a.count() as int).unwrap(),
))]
#[cfg_attr(verus_keep_ghost, verifier::loop_isolation(false))]
pub(super) fn resolve(
    a: &NodeArena,
    block: NodeId,
    children: &[NodeId],
    p: usize,
    up: bool,
) -> Result<(NodeId, usize), usize> {
    let mut stack = Vec::with_capacity(children.len());
    push_children(&mut stack, children);
    let mut start = 0usize;
    let mut last = (block, 0usize);
    #[cfg(verus_keep_ghost)]
    #[verifier::spec]
    let mut fuel: int;
    #[cfg(verus_keep_ghost)]
    proof! {
        fuel = a.count() as int;
        total(*a, stack@, fuel, p as int, up, 0, (block, 0));
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            start <= p,
            0 <= fuel,
            walk(*a, stack@, fuel, p as int, up, start as int, last).is_some(),
            walk(*a, stack@, fuel, p as int, up, start as int, last) ==
                walk(*a, push_order(Seq::empty(), children@, 0), a.count() as int, p as int, up, 0, (block, 0)),
        decreases fuel,
    ))]
    while !stack.is_empty() {
        let id = stack.pop().unwrap();
        let node = a.get(id).expect("linked nodes exist");
        let NodeKind::Inline(kind) = &node.kind else {
            unreachable!("text blocks contain only inlines")
        };
        #[cfg(verus_keep_ghost)]
        proof! { fuel = fuel - 1; }
        let Some(len) = kind.direct_offset_len() else {
            push_children(&mut stack, &node.children);
            continue;
        };
        if let Some(offset) = crate::coordinates::local(p, start, len, up) {
            return Ok((id, offset));
        }
        last = (id, len);
        start += len;
    }
    if p == start { Ok(last) } else { Err(start) }
}
