use super::{id::NodeId, node::Node, store::Store};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        arena.indexed(),
        old(stack)@.len() > 0 ==> arena.nodes@.contains_key(old(stack)@.last().0),
    ensures
        r.is_some() == (old(stack)@.len() > 0),
        r.is_none() ==> final(stack)@ == old(stack)@,
        r.is_some() ==> final(stack)@ == old(stack)@.drop_last()
            && r.unwrap().id == old(stack)@.last()
            && *r.unwrap() == arena.nodes@[old(stack)@.last().0],
))]
pub(super) fn pop_live<'a, K>(
    arena: &'a Store<Node<K>>,
    stack: &mut Vec<NodeId>,
) -> Option<&'a Node<K>> {
    let id = stack.pop()?;
    Some(arena.get(id).expect("node ID refers to a live node"))
}

#[cfg_attr(verus_keep_ghost, verus_spec(
    ensures final(stack)@ == old(stack)@ + children@.reverse(),
))]
pub(super) fn descend(stack: &mut Vec<NodeId>, children: &[NodeId]) {
    let mut i = children.len();
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= children.len(),
            stack@ == old(stack)@ + children@.reverse().take(children.len() - i),
        decreases i,
    ))]
    while i > 0 {
        i -= 1;
        stack.push(children[i]);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(stack@ =~= old(stack)@ + children@.reverse().take(children.len() - i));
        }
    }
    #[cfg(verus_keep_ghost)]
    proof! { assert(children@.reverse().take(children.len() as int) =~= children@.reverse()); }
}

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
pub(super) enum WalkStep<T> {
    Descend(T),
    SkipChildren(T),
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        arena.indexed(),
        old(stack)@.len() > 0 ==> arena.nodes@.contains_key(old(stack)@.last().0)
            && visit.requires((&arena.nodes@[old(stack)@.last().0],)),
    ensures
        r.is_some() == (old(stack)@.len() > 0),
        r.is_none() ==> final(stack)@ == old(stack)@,
        r.is_some() ==> {
            let node = &arena.nodes@[old(stack)@.last().0];
            let rest = old(stack)@.drop_last();
            (visit.ensures((node,), WalkStep::Descend(r.unwrap()))
                && final(stack)@ == rest + node.children@.reverse())
            || (visit.ensures((node,), WalkStep::SkipChildren(r.unwrap()))
                && final(stack)@ == rest)
        },
))]
pub(super) fn next<'doc, K, T, F: Fn(&'doc Node<K>) -> WalkStep<T>>(
    arena: &'doc Store<Node<K>>,
    stack: &mut Vec<NodeId>,
    visit: &F,
) -> Option<T> {
    let node = pop_live(arena, stack)?;
    Some(match visit(node) {
        WalkStep::Descend(item) => {
            descend(stack, node.children.as_slice());
            item
        }
        WalkStep::SkipChildren(item) => item,
    })
}
