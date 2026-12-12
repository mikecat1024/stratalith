// Prove the numerical preconditions of the production loop from block sizes.
// A state maps each live text block to its length in cursor units.
use crate::{NodeId, remap::*};
use vstd::prelude::*;

verus! {
type Sizes = Map<NodeId, usize>;

spec fn inside(s: Sizes, p: BlockPosition) -> bool {
    s.contains_key(p.block) && p.offset <= s[p.block]
}

spec fn transition(s: Sizes, c: Change, t: Sizes) -> bool {
    match c {
        Change::Insert { block, offset, len } => {
            &&& s.contains_key(block)
            &&& offset <= s[block]
            &&& s[block] + len <= usize::MAX
            &&& t == s.insert(block, (s[block] + len) as usize)
        },
        Change::Delete { block, start, end } => {
            &&& s.contains_key(block)
            &&& start <= end <= s[block]
            &&& t == s.insert(block, (s[block] - (end - start)) as usize)
        },
        Change::Split { left, right, offset } => {
            &&& s.contains_key(left)
            &&& !s.contains_key(right)
            &&& offset <= s[left]
            &&& t == s.insert(left, offset).insert(right, (s[left] - offset) as usize)
        },
        Change::Join { left, right, offset } => {
            &&& left != right && s.contains_key(left) && s.contains_key(right)
            &&& offset == s[left]
            &&& offset + s[right] <= usize::MAX
            &&& t == s.remove(right).insert(left, (offset + s[right]) as usize)
        },
        Change::RemoveBlock { block, into } => {
            // Removed containers have no text coordinate entry.
            &&& t == s.remove(block)
            &&& inside(t, into)
        },
    }
}

proof fn preserve(s: Sizes, c: Change, t: Sizes, p: BlockPosition)
    requires inside(s, p), transition(s, c, t),
    ensures
        valid(p, c),
        0 <= step(p, c).1 <= usize::MAX,
        inside(t, BlockPosition { block: step(p, c).0, offset: step(p, c).1 as usize, ..p }),
{
    match c {
        Change::Insert { .. } => {},
        Change::Delete { .. } => {},
        Change::Split { .. } => {},
        Change::Join { .. } => {},
        Change::RemoveBlock { .. } => {},
    }
}

proof fn induct(cs: Seq<Change>, states: Seq<Sizes>, p: BlockPosition, n: int)
    requires
        states.len() == cs.len() + 1,
        0 <= n <= cs.len(),
        inside(states[0], p),
        forall|i: int| 0 <= i < cs.len() ==> transition(states[i], #[trigger] cs[i], states[i+1]),
    ensures
        inside(states[n], prefix(cs, p, n)),
        forall|i: int| 0 <= i < n ==> #[trigger] valid(prefix(cs, p, i), cs[i]),
    decreases n,
{
    if n > 0 {
        induct(cs, states, p, n - 1);
        preserve(states[n-1], cs[n-1], states[n], prefix(cs, p, n-1));
    }
}

fn mapped_position(cs: &[Change], p: BlockPosition, Ghost(states): Ghost<Seq<Sizes>>)
    -> (r: BlockPosition)
    requires
        states.len() == cs.len() + 1,
        inside(states[0], p),
        forall|i: int| 0 <= i < cs.len() ==> transition(states[i], #[trigger] cs@[i], states[i+1]),
    ensures inside(states.last(), r), r.affinity == p.affinity,
{
    proof {
        induct(cs@, states, p, cs.len() as int);
    }
    apply(cs, p)
}
}
