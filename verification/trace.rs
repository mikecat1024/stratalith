// Prove the numerical preconditions of the production loop from block sizes.
// A state maps each live text block to its length in cursor units.
use crate::{NodeId, remap::*};
use vstd::prelude::*;

verus! {
type Sizes = Map<NodeId, usize>;

spec fn inside(s: Sizes, p: TextBlockPosition) -> bool {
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
            &&& into.is_some() && inside(t, into.unwrap())
        },
        Change::InsertFragment { at, prefix, caret, suffix } => {
            &&& inside(s, at)
            &&& inside(t, caret)
            &&& t.contains_key(prefix) && at.offset <= t[prefix]
            &&& t.contains_key(suffix.block)
            &&& suffix.offset + s[at.block] - at.offset <= t[suffix.block]
            &&& forall|b: NodeId| b != at.block && #[trigger] s.contains_key(b) ==>
                t.contains_key(b) && s[b] <= t[b]
        },
    }
}

proof fn preserve(s: Sizes, c: Change, t: Sizes, p: TextBlockPosition)
    requires inside(s, p), transition(s, c, t),
    ensures
        valid(p, c),
        0 <= step(p, c).1 <= usize::MAX,
        inside(t, TextBlockPosition { block: step(p, c).0, offset: step(p, c).1 as usize, affinity: affinity(p, c) }),
{
    match c {
        Change::Insert { .. } => {},
        Change::Delete { .. } => {},
        Change::Split { .. } => {},
        Change::Join { .. } => {},
        Change::RemoveBlock { .. } => {},
        Change::InsertFragment { .. } => {},
    }
}

proof fn induct(cs: Seq<Change>, states: Seq<Sizes>, p: TextBlockPosition, n: int)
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

fn mapped_position(cs: &[Change], p: TextBlockPosition, Ghost(states): Ghost<Seq<Sizes>>)
    -> (r: Result<TextBlockPosition, NodeId>)
    requires
        states.len() == cs.len() + 1,
        inside(states[0], p),
        forall|i: int| 0 <= i < cs.len() ==> transition(states[i], #[trigger] cs@[i], states[i+1]),
    ensures r.is_ok(), inside(states.last(), r.unwrap()),
{
    proof {
        induct(cs@, states, p, cs.len() as int);
    }
    apply(cs, p)
}
}

verus! {
// Connect the records emitted by a single text replacement to the same
// length transitions used by the arbitrary-trace theorem.
fn replacement_trace(
    location: TextBlockPosition, prefix_len: usize, removed: usize, inserted: usize,
    suffix: usize, Ghost(s): Ghost<Sizes>,
) -> (changes: Vec<Change>)
    requires
        s.contains_key(location.block),
        suffix <= removed, suffix <= inserted,
        location.offset + prefix_len + removed <= s[location.block],
        s[location.block] - removed + inserted <= usize::MAX,
    ensures
        ({
            let b = location.block;
            let mid = s.insert(b, (s[b] - removed + suffix) as usize);
            let end = s.insert(b, (s[b] - removed + inserted) as usize);
            let n: int = if removed > suffix { 1 } else { 0 };
            &&& changes@.len() == n + (if inserted > suffix { 1int } else { 0int })
            &&& if removed > suffix { transition(s, changes@[0], mid) } else { s == mid }
            &&& if inserted > suffix { transition(mid, changes@[n], end) } else { mid == end }
        }),
{
    let mut changes = Vec::new();
    record_replacement(location, prefix_len, removed, inserted, suffix, &mut changes);
    proof {
        let b = location.block;
        let mid = s.insert(b, (s[b] - removed + suffix) as usize);
        let end = s.insert(b, (s[b] - removed + inserted) as usize);
        if removed == suffix {
            assert(s =~= mid);
        }
        if inserted > suffix {
            assert(mid.insert(b, (mid[b] + (inserted - suffix)) as usize) =~= end);
        }
    }
    changes
}
}
