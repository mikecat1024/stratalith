use crate::{
    Document, NodeId, NodeKind, TextBlockPosition,
    forest::{children, edge, forest},
    node::Node,
    removals::{chosen, first, in_root, live_block},
    traversal::{Ids, advance, coverage, extend, follows, top_live},
    wrap::sound,
};
use vstd::prelude::*;

verus! {
type Tree = Map<u64, Node<NodeKind>>;
type Rank = Map<u64, nat>;

pub(crate) open spec fn available(d: Document) -> bool {
    exists|id: NodeId| #[trigger] live_block(d.arena.nodes@, id)
}

spec fn exhausted(m: Tree, ids: Ids) -> bool {
    &&& forall|x: NodeId| #[trigger] ids.contains(x) ==> !live_block(m, x)
    &&& forall|p: NodeId, x: NodeId| ids.contains(p) && #[trigger] children(m, p.0).contains(x)
        ==> ids.contains(x)
}

// A failed search has enough fuel to expand every child of every visited node.
proof fn finish(
    m: Tree, rank: Rank, root: NodeId, seen: Ids, stacks: Seq<Ids>, choices: Seq<bool>,
) -> (ids: Ids)
    requires
        forest(m, rank), m.contains_key(root.0),
        follows(m, root, seen, stacks, choices),
        forall|i: int| 0 <= i < seen.len() ==> #[trigger] choices[i] && !live_block(m, seen[i]),
        first(m, stacks.last(), (m.dom().len() - seen.len()) as nat).is_none(),
    ensures ids.contains(root), exhausted(m, ids),
    decreases m.dom().len() - seen.len(),
{
    let stack = stacks.last();
    if stack.len() == 0 {
        coverage(m, rank, root, seen, stacks, choices);
        assert forall|x: NodeId| #[trigger] seen.contains(x) implies !live_block(m, x) by {
            let i = seen.index_of(x);
            assert(choices[i]);
        }
        assert forall|p: NodeId, x: NodeId| seen.contains(p) && #[trigger] children(m, p.0).contains(x)
            implies seen.contains(x) by {
            let i = seen.index_of(p);
            assert(choices[i] && children(m, seen[i].0).contains(x));
        }
        seen
    } else {
        top_live(m, rank, root, seen, stacks, choices);
        let id = stack.last();
        let next = advance(m, stack, true);
        assert(!live_block(m, id));
        extend(m, root, seen, stacks, choices, next, true);
        assert forall|i: int| 0 <= i < seen.push(id).len() implies
            #[trigger] choices.push(true)[i] && !live_block(m, seen.push(id)[i]) by {
            if i < seen.len() { assert(choices[i]); }
        }
        finish(m, rank, root, seen.push(id), stacks.push(next), choices.push(true))
    }
}

// Follow parent links to the root whose failed search would have visited x.
proof fn reached(d: Document, rank: Rank, x: NodeId) -> (ids: Ids)
    requires sound(d), forest(d.arena.nodes@, rank), d.arena.nodes@.contains_key(x.0),
        chosen(d.arena.nodes@, d.blocks@, None),
    ensures ids.contains(x), exhausted(d.arena.nodes@, ids),
    decreases rank[x.0],
{
    let m = d.arena.nodes@;
    if let Some(p) = m[x.0].parent {
        assert(edge(m, p.0, x, rank));
        reached(d, rank, p)
    } else {
        assert(d.blocks@.contains(x));
        let i = d.blocks@.index_of(x);
        assert(in_root(m, d.blocks@[i]).is_none());
        finish(m, rank, x, seq![], seq![seq![x]], seq![])
    }
}

pub(crate) proof fn complete(d: Document, at: Option<TextBlockPosition>)
    requires sound(d), chosen(d.arena.nodes@, d.blocks@, at),
    ensures
        at.is_some() == available(d),
        at.is_some() ==> live_block(d.arena.nodes@, at.unwrap().block) && at.unwrap().offset == 0,
{
    let m = d.arena.nodes@;
    if let Some(p) = at {
        assert(live_block(m, p.block));
    } else if available(d) {
        let x = choose|id: NodeId| #[trigger] live_block(m, id);
        let rank = choose|r: Rank| #[trigger] forest(m, r);
        reached(d, rank, x);
    }
}
}
