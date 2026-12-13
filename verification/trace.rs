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
        r.unwrap() == prefix(cs@, p, cs.len() as int),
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
spec fn replacement_steps(
    s: Sizes, location: TextBlockPosition, a: Seq<char>, b: Seq<char>,
    changes: Seq<Change>, p: usize, suffix: usize,
) -> bool {
    let id = location.block;
    let removed = a.len() - p - suffix;
    let inserted = b.len() - p - suffix;
    let mid = s.insert(id, (s[id] - removed) as usize);
    let end = s.insert(id, (s[id] - a.len() + b.len()) as usize);
    let n: int = if removed > 0 { 1 } else { 0 };
    &&& common_ends(a, b, p as int, suffix as int)
    &&& a.take(p as int) + b.subrange(p as int, b.len() - suffix) + a.skip(a.len() - suffix) == b
    &&& changes.len() == n + (if inserted > 0 { 1int } else { 0int })
    &&& if removed > 0 { transition(s, changes[0], mid) } else { s == mid }
    &&& if inserted > 0 { transition(mid, changes[n], end) } else { mid == end }
}

proof fn replacement_records_to_steps(
    s: Sizes, location: TextBlockPosition, a: Seq<char>, b: Seq<char>,
    changes: Seq<Change>, p: usize, suffix: usize,
)
    requires
        s.contains_key(location.block),
        location.offset + a.len() <= s[location.block],
        s[location.block] - a.len() + b.len() <= usize::MAX,
        common_ends(a, b, p as int, suffix as int),
        changes == replacement_records(Seq::empty(), location, p,
            (a.len() - p) as usize, (b.len() - p) as usize, suffix),
    ensures replacement_steps(s, location, a, b, changes, p, suffix),
{
    let id = location.block;
    let removed = a.len() - p - suffix;
    let inserted = b.len() - p - suffix;
    let mid = s.insert(id, (s[id] - removed) as usize);
    let end = s.insert(id, (s[id] - a.len() + b.len()) as usize);
    if removed == 0 { assert(s =~= mid); }
    if inserted > 0 {
        assert(mid.insert(id, (mid[id] + inserted) as usize) =~= end);
    }
    assert(b.take(p as int) + b.subrange(p as int, b.len() - suffix)
        + b.skip(b.len() - suffix) =~= b);
}

proof fn replacement_trace(
    location: TextBlockPosition, a: Seq<char>, b: Seq<char>, prior: Seq<Change>,
    changes: Seq<Change>, s: Sizes,
)
    requires
        s.contains_key(location.block),
        location.offset + a.len() <= s[location.block],
        s[location.block] - a.len() + b.len() <= usize::MAX,
        crate::text::recorded(Some(location), a, b, prior, changes),
    ensures
        prior.len() <= changes.len(), changes.take(prior.len() as int) == prior,
        exists|p: usize, suffix: usize| #[trigger] replacement_steps(
            s, location, a, b, changes.skip(prior.len() as int), p, suffix,
        ),
{
    hide(replacement_steps);
    let (p, suffix) = choose|p: usize, suffix: usize|
        #[trigger] common_ends(a, b, p as int, suffix as int)
        && changes == replacement_records(prior, location, p,
            (a.len() - p) as usize, (b.len() - p) as usize, suffix);
    let delta = replacement_records(Seq::empty(), location, p, (a.len() - p) as usize,
        (b.len() - p) as usize, suffix);
    assert(changes =~= prior + delta);
    assert(changes.take(prior.len() as int) =~= prior);
    assert(changes.skip(prior.len() as int) =~= delta);
    replacement_records_to_steps(s, location, a, b, delta, p, suffix);
}

spec fn extends_history(
    history: Seq<Sizes>, changes: Seq<Change>, end: Sizes, states: Seq<Sizes>,
) -> bool {
    &&& states.len() == changes.len() + 1
    &&& states.last() == end
    &&& history.len() <= states.len()
    &&& states.take(history.len() as int) == history
    &&& forall|i: int| 0 <= i < changes.len() ==>
        transition(states[i], #[trigger] changes[i], states[i+1])
}

spec fn continued(history: Seq<Sizes>, changes: Seq<Change>, end: Sizes) -> bool {
    exists|states: Seq<Sizes>| #[trigger] extends_history(history, changes, end, states)
}

fn map_replacement(
    cursor: TextBlockPosition, changes: &Vec<Change>,
    Ghost(location): Ghost<TextBlockPosition>, Ghost(original): Ghost<Seq<char>>,
    Ghost(after): Ghost<Seq<char>>, Ghost(prior): Ghost<Seq<Change>>,
    Ghost(history): Ghost<Seq<Sizes>>, Ghost(s): Ghost<Sizes>,
) -> (r: Result<TextBlockPosition, NodeId>)
    requires
        history.len() == prior.len() + 1, history.last() == s,
        inside(history[0], cursor),
        forall|i: int| 0 <= i < prior.len() ==>
            transition(history[i], #[trigger] prior[i], history[i+1]),
        crate::text::recorded(Some(location), original, after, prior, changes@),
        s.contains_key(location.block),
        location.offset + original.len() <= s[location.block],
        s[location.block] - original.len() + after.len() <= usize::MAX,
    ensures
        r.is_ok(),
        prior.len() <= changes@.len(),
        changes@.take(prior.len() as int) == prior,
        continued(history, changes@, s.insert(location.block,
            (s[location.block] - original.len() + after.len()) as usize)),
        inside(s.insert(location.block,
            (s[location.block] - original.len() + after.len()) as usize), r.unwrap()),
{
    hide(transition);
    hide(common_ends);
    let ghost count = prior.len() as int;
    proof { replacement_trace(location, original, after, prior, changes@, s); }
    let ghost states = {
        let (p, suffix) = choose|p: usize, suffix: usize| #[trigger] replacement_steps(
            s, location, original, after, changes@.skip(count), p, suffix,
        );
        let id = location.block;
        let mid = s.insert(id, (s[id] - original.len() + p + suffix) as usize);
        let end = s.insert(id, (s[id] - original.len() + after.len()) as usize);
        let path = if original.len() > p + suffix { history.push(mid) } else { history };
        if after.len() > p + suffix { path.push(end) } else { path }
    };
    proof {
        assert forall|i: int| 0 <= i < changes.len() implies
            transition(states[i], #[trigger] changes@[i], states[i+1]) by {
            if i < count {
                assert(prior[i] == changes@[i]);
                assert(states[i+1] == history[i+1]);
            } else {
                assert(i == count || i == count + 1);
                assert(changes@.skip(count)[i-count] == changes@[i]);
            }
        }
        assert(states.take(history.len() as int) =~= history);
        let end = s.insert(location.block, (s[location.block] - original.len() + after.len()) as usize);
        assert(extends_history(history, changes@, end, states));
        assert(continued(history, changes@, end));
    }
    mapped_position(changes.as_slice(), cursor, Ghost(states))
}
}

use crate::ancestor::{nearest, exposed, nearest_block};

verus! {
pub(crate) open spec fn keys(nodes: Seq<NodeId>) -> Seq<u64> {
    nodes.map_values(|id: NodeId| id.0)
}

pub(crate) proof fn live_bound(nodes: Seq<NodeId>, live: Set<u64>)
    requires nodes.no_duplicates(), keys(nodes).to_set().subset_of(live),
    ensures nodes.len() <= live.len(),
{
    nodes.lemma_no_duplicates_injective(|id: NodeId| id.0);
    keys(nodes).unique_seq_to_set();
    vstd::set_lib::lemma_len_subset(keys(nodes).to_set(), live);
}

pub(crate) open spec fn ids(visits: Seq<(NodeId, usize)>) -> Seq<NodeId> {
    visits.map_values(|entry: (NodeId, usize)| entry.0)
}

// Any complete cursor scan of the nearest text block includes the target
// when all ancestors between it and the block are expanded.
proof fn path_visited(
    m: Map<u64, Node<crate::NodeKind>>, d: Map<u64, nat>, target: NodeId, block: NodeId,
    seen: Seq<NodeId>, stacks: Seq<Seq<NodeId>>, choices: Seq<bool>,
)
    requires
        forest(m, d), m.contains_key(target.0),
        nearest(m, d, target) == Some(block), exposed(m, d, target),
        crate::cursor::finished(m, block, crate::cursor::subtree_width(m, block) as usize,
            seen, stacks, choices),
    ensures seen.contains(target),
    decreases d[target.0],
{
    if block == target {
        assert(seen[0] == target);
    } else {
        let parent = m[target.0].parent.unwrap();
        assert(crate::forest::edge(m, parent.0, target, d));
        path_visited(m, d, parent, block, seen, stacks, choices);
        let j = seen.index_of(parent);
        assert(seen[j] == parent);
        assert(choices[j]);
        assert(children(m, seen[j].0).contains(target));
        assert(exists|k: int| 0 <= k < seen.len() && #[trigger] choices[k]
            && children(m, seen[k].0).contains(target));
    }
}

// A pending target must have been pushed by a visit that expanded its
// parent. Repeating this argument rules out hits inside image descriptions.
proof fn pending_exposed(
    m: Map<u64, Node<crate::NodeKind>>, d: Map<u64, nat>, target: NodeId, block: NodeId,
    seen: Seq<NodeId>, stacks: Seq<Seq<NodeId>>, choices: Seq<bool>, n: int,
)
    requires
        forest(m, d), m.contains_key(target.0),
        nearest(m, d, target) == Some(block), crate::ancestor::is_block(m[block.0].kind),
        crate::traversal::follows(m, block, seen, stacks, choices),
        0 <= n <= seen.len(), stacks[n].contains(target),
        forall|i: int| 0 <= i < seen.len() ==>
            #[trigger] choices[i] == !crate::cursor::atomic(m[seen[i].0].kind),
    ensures exposed(m, d, target),
    decreases n,
{
    if !crate::ancestor::is_block(m[target.0].kind) {
        assert(target != block);
        crate::traversal::origin(m, block, seen, stacks, choices, n, target);
        let i = choose|i: int| 0 <= i < n && #[trigger] choices[i]
            && children(m, seen[i].0).contains(target);
        let parent = seen[i];
        assert(crate::forest::edge(m, parent.0, target, d));
        assert(crate::traversal::step(m, seen, stacks, choices, i));
        assert(stacks[i].contains(parent));
        pending_exposed(m, d, parent, block, seen, stacks, choices, i);
    }
}

fn resolve(
    arena: &Store<Node<crate::NodeKind>>, target: NodeId,
    Ghost(block): Ghost<NodeId>, Ghost(d): Ghost<Map<u64, nat>>,
) -> (r: Option<TextBlockPosition>)
    requires
        arena.indexed(), forest(arena.nodes@, d), arena.nodes@.contains_key(target.0),
        nearest(arena.nodes@, d, target) == Some(block),
        crate::cursor::subtree_width(arena.nodes@, block) <= usize::MAX,
    ensures
        r == crate::offset::location(arena.nodes@, d, target),
        r.is_some() == exposed(arena.nodes@, d, target),
        r.is_some() == crate::cursor::lookup(arena.nodes@, block, Some(target)).is_some(),
        arena.nodes@.contains_key(block.0),
        r.is_some() ==> r.unwrap().block == block
            && r.unwrap().affinity == Affinity::Downstream
            && r.unwrap().offset + crate::cursor::node_width(arena.nodes@[target.0].kind)
                <= crate::cursor::subtree_width(arena.nodes@, block),
{
    let node = arena.get(target).unwrap();
    let found = nearest_block(arena, node).unwrap();
    let at = crate::offset::position(arena, found, target);
    proof {
        let m = arena.nodes@;
        if at.is_none() && exposed(m, d, target) {
            let (seen, stacks, choices) = choose|seen: Seq<NodeId>, stacks: Seq<Seq<NodeId>>, choices: Seq<bool>|
                #[trigger] crate::cursor::finished(m, block, crate::cursor::subtree_width(m, block) as usize,
                    seen, stacks, choices) && !seen.contains(target);
            path_visited(m, d, target, block, seen, stacks, choices);
        } else if at.is_some() {
            let (seen, stacks, choices) = choose|seen: Seq<NodeId>, stacks: Seq<Seq<NodeId>>, choices: Seq<bool>|
                #[trigger] crate::cursor::before_target(m, block, target, at.unwrap().offset, seen, stacks, choices);
            assert(stacks.last().contains(target));
            pending_exposed(m, d, target, block, seen, stacks, choices, seen.len() as int);
        }
    }
    at
}

pub(crate) open spec fn same_tree(
    m: Map<u64, Node<crate::NodeKind>>, n: Map<u64, Node<crate::NodeKind>>,
) -> bool {
    &&& n.dom() == m.dom()
    &&& forall|k: u64| #[trigger] m.contains_key(k) ==>
        n[k].id == m[k].id && n[k].parent == m[k].parent && n[k].children@ == m[k].children@
}

pub(crate) proof fn write_preserves(
    m: Map<u64, Node<crate::NodeKind>>, d: Map<u64, nat>, roots: Seq<NodeId>,
    target: NodeId, value: String,
)
    requires forest(m, d), roots_match(m, roots), m.contains_key(target.0),
        crate::text::field(m[target.0].kind).is_some(),
    ensures ({
        let n = m.insert(target.0, crate::text::written(m[target.0], value));
        &&& forest(n, d)
        &&& roots_match(n, roots)
        &&& same_tree(m, n)
        &&& crate::text::field(n[target.0].kind) == Some(value)
        &&& crate::cursor::node_width(n[target.0].kind) == value@.len()
    }),
{
    let n = m.insert(target.0, crate::text::written(m[target.0], value));
    assert(n.dom() =~= m.dom());
    assert(same_tree(m, n));
    assert forall|p: u64| #[trigger] children(n, p).no_duplicates() by {
        assert(children(n, p) == children(m, p));
    }
    assert forall|p: u64, c: NodeId| #[trigger] crate::forest::edge(n, p, c, d) by {
        assert(crate::forest::edge(m, p, c, d));
        assert(children(n, p) == children(m, p));
    }
    assert forall|id: NodeId| #[trigger] roots.contains(id) ==
        (n.contains_key(id.0) && n[id.0].parent.is_none()) by {
        if m.contains_key(id.0) { assert(m[id.0].parent == n[id.0].parent); }
    }
    match m[target.0].kind {
        crate::NodeKind::Text(_) => {},
        crate::NodeKind::Code(_) => {},
        crate::NodeKind::CodeBlock(_) => {},
        _ => {},
    }
}

proof fn width_unfold(
    m: Map<u64, Node<crate::NodeKind>>, stack: Seq<NodeId>, fuel: nat, target: NodeId, base: nat,
)
    requires stack.len() > 0, fuel > 0,
    ensures ({
        let id = stack.last();
        let kind = m[id.0].kind;
        let next = crate::traversal::advance(m, stack, !crate::cursor::atomic(kind));
        let w = crate::cursor::node_width(kind);
        let f = (fuel - 1) as nat;
        &&& crate::cursor::pending_width(m, stack, fuel) == w + crate::cursor::pending_width(m, next, f)
        &&& crate::cursor::pending_offset(m, stack, fuel, Some(target), base) ==
            if id == target { Some(base) }
            else { crate::cursor::pending_offset(m, next, f, Some(target), base + w) }
    }),
{
}

// A text write keeps the stack transitions unchanged. Only the visit to
// the target can contribute a different width, and it occurs at most once.
pub(crate) proof fn width_after_write(
    m: Map<u64, Node<crate::NodeKind>>, n: Map<u64, Node<crate::NodeKind>>,
    d: Map<u64, nat>, root: NodeId, target: NodeId,
    seen: Seq<NodeId>, stack: Seq<NodeId>, fuel: nat, base: nat,
)
    requires
        forest(m, d), same_tree(m, n), crate::traversal::frontier(m, d, root, seen, stack),
        m.contains_key(target.0),
        crate::cursor::atomic(m[target.0].kind), crate::cursor::atomic(n[target.0].kind),
        forall|k: u64| k != target.0 && m.contains_key(k) ==> #[trigger] n[k] == m[k],
    ensures ({
        let hit = crate::cursor::pending_offset(m, stack, fuel, Some(target), base).is_some();
        let before = crate::cursor::pending_width(m, stack, fuel);
        let after = crate::cursor::pending_width(n, stack, fuel);
        &&& seen.contains(target) ==> !hit
        &&& !hit ==> before == after
        &&& hit ==> after + crate::cursor::node_width(m[target.0].kind)
            == before + crate::cursor::node_width(n[target.0].kind)
    }),
    decreases fuel,
{
    hide(forest);
    hide(crate::cursor::pending_width);
    hide(crate::cursor::pending_offset);
    hide(crate::cursor::atomic);
    hide(crate::cursor::node_width);
    if stack.len() > 0 && fuel > 0 {
        width_unfold(m, stack, fuel, target, base);
        width_unfold(n, stack, fuel, target, base);
        let id = stack.last();
        assert(stack.contains(id));
        let expand = !crate::cursor::atomic(m[id.0].kind);
        let next = crate::traversal::advance(m, stack, expand);
        if id != target { assert(n[id.0] == m[id.0]); }
        assert(children(n, id.0) == children(m, id.0));
        assert(next == crate::traversal::advance(n, stack, !crate::cursor::atomic(n[id.0].kind)));
        crate::traversal::preserve(m, d, root, seen, stack, expand);
        if id == target {
            assert(seen.push(id)[seen.len() as int] == target);
            assert(seen.push(id).contains(target));
        } else if seen.contains(target) {
            assert(seen.push(id)[seen.index_of(target)] == target);
            assert(seen.push(id).contains(target));
        }
        width_after_write(m, n, d, root, target, seen.push(id), next, (fuel - 1) as nat,
            base + crate::cursor::node_width(m[id.0].kind));
        let f = (fuel - 1) as nat;
        let w = crate::cursor::node_width(m[id.0].kind);
        let v = crate::cursor::node_width(n[id.0].kind);
        assert(crate::cursor::pending_width(m, stack, fuel) ==
            w + crate::cursor::pending_width(m, next, f));
        assert(crate::cursor::pending_width(n, stack, fuel) ==
            v + crate::cursor::pending_width(n, next, f));
        if id == target {
            assert(!seen.contains(target));
            assert(crate::cursor::pending_offset(m, stack, fuel, Some(target), base).is_some());
            assert(crate::cursor::pending_offset(m, next, f, Some(target), base + w).is_none());
            assert(crate::cursor::pending_width(m, next, f) == crate::cursor::pending_width(n, next, f));
        } else {
            assert(w == v);
            assert(crate::cursor::pending_offset(m, stack, fuel, Some(target), base) ==
                crate::cursor::pending_offset(m, next, f, Some(target), base + w));
            if crate::cursor::pending_offset(m, next, f, Some(target), base + w).is_some() {
                assert(!seen.contains(target));
                assert(crate::cursor::pending_width(n, next, f) + crate::cursor::node_width(m[target.0].kind)
                    == crate::cursor::pending_width(m, next, f) + crate::cursor::node_width(n[target.0].kind));
            } else {
                assert(crate::cursor::pending_width(m, next, f) == crate::cursor::pending_width(n, next, f));
            }
        }
    } else {
        assert(crate::cursor::pending_width(m, stack, fuel) == 0) by {
            reveal(crate::cursor::pending_width);
        }
        assert(crate::cursor::pending_width(n, stack, fuel) == 0) by {
            reveal(crate::cursor::pending_width);
        }
        assert(crate::cursor::pending_offset(m, stack, fuel, Some(target), base).is_none()) by {
            reveal(crate::cursor::pending_offset);
        }
    }
}

// If the changed field is never visited, every lookup sees the same stack
// transitions and the same running offset, including unsuccessful searches.
proof fn hidden_offsets(
    m: Map<u64, Node<crate::NodeKind>>, n: Map<u64, Node<crate::NodeKind>>,
    d: Map<u64, nat>, root: NodeId, seen: Seq<NodeId>,
    target: NodeId, stack: Seq<NodeId>, fuel: nat, base: nat, query: NodeId,
)
    requires
        forest(m, d), crate::traversal::frontier(m, d, root, seen, stack),
        forall|k: u64| k != target.0 && m.contains_key(k) ==> #[trigger] n[k] == m[k],
        n.dom() == m.dom(),
        crate::cursor::pending_offset(m, stack, fuel, Some(target), base).is_none(),
    ensures
        crate::cursor::pending_offset(m, stack, fuel, Some(query), base)
            == crate::cursor::pending_offset(n, stack, fuel, Some(query), base),
    decreases fuel,
{
    hide(crate::cursor::atomic);
    hide(crate::cursor::node_width);
    if stack.len() > 0 && fuel > 0 {
        let id = stack.last();
        assert(id != target);
        assert(stack.contains(id));
        assert(n[id.0] == m[id.0]);
        let kind = m[id.0].kind;
        let expand = !crate::cursor::atomic(kind);
        let next = crate::traversal::advance(m, stack, expand);
        assert(next == crate::traversal::advance(n, stack, expand));
        crate::traversal::preserve(m, d, root, seen, stack, expand);
        hidden_offsets(m, n, d, root, seen.push(id), target, next, (fuel - 1) as nat,
            base + crate::cursor::node_width(kind), query);
    }
}

// No enclosing text block is needed for a field write. Missing IDs and
// incompatible fields must leave both the arena and the prior trace intact.
fn replace_without_block(
    arena: &mut Store<Node<crate::NodeKind>>, target: NodeId,
    text: String, changes: &mut Vec<Change>,
    Ghost(d): Ghost<Map<u64, nat>>, Ghost(roots): Ghost<Seq<NodeId>>,
) -> (r: Result<(), crate::text::ReplaceError>)
    requires
        old(arena).indexed(), forest(old(arena).nodes@, d), roots_match(old(arena).nodes@, roots),
        old(arena).nodes@.contains_key(target.0) ==> nearest(old(arena).nodes@, d, target).is_none(),
    ensures
        final(changes)@ == old(changes)@,
        final(arena).indexed(), final(arena).next_id == old(arena).next_id,
        forest(final(arena).nodes@, d), roots_match(final(arena).nodes@, roots),
        same_tree(old(arena).nodes@, final(arena).nodes@),
        r.is_ok() == (old(arena).nodes@.contains_key(target.0)
            && crate::text::field(old(arena).nodes@[target.0].kind).is_some()),
        r.is_err() ==> final(arena).nodes@ == old(arena).nodes@,
        r.is_ok() ==> {
            let m = old(arena).nodes@;
            let n = final(arena).nodes@;
            let value = crate::text::field(n[target.0].kind);
            &&& value.is_some() && value.unwrap()@ == text@
            &&& n == m.insert(target.0, crate::text::written(m[target.0], value.unwrap()))
        },
{
    let ghost m = arena.nodes@;
    let ghost after = text@;
    proof { assert(crate::text::fits(m, d, target, after.len())); }
    let result = crate::text::replace(arena, target, text, changes);
    proof {
        if result.is_ok() {
            let value = crate::text::field(arena.nodes@[target.0].kind).unwrap();
            write_preserves(m, d, roots, target, value);
            assert(crate::offset::location(m, d, target).is_none());
        }
    }
    result
}

fn replace_hidden(
    arena: &mut Store<Node<crate::NodeKind>>, target: NodeId,
    text: String, changes: &mut Vec<Change>,
    Ghost(block): Ghost<NodeId>, Ghost(d): Ghost<Map<u64, nat>>, Ghost(roots): Ghost<Seq<NodeId>>,
)
    requires
        old(arena).indexed(), forest(old(arena).nodes@, d), old(arena).nodes@.contains_key(target.0),
        roots_match(old(arena).nodes@, roots),
        nearest(old(arena).nodes@, d, target) == Some(block), !exposed(old(arena).nodes@, d, target),
        crate::cursor::subtree_width(old(arena).nodes@, block) <= usize::MAX,
        crate::text::field(old(arena).nodes@[target.0].kind).is_some(),
    ensures
        final(changes)@ == old(changes)@,
        final(arena).indexed(), final(arena).next_id == old(arena).next_id,
        forest(final(arena).nodes@, d), roots_match(final(arena).nodes@, roots),
        same_tree(old(arena).nodes@, final(arena).nodes@),
        ({
            let n = final(arena).nodes@;
            let m = old(arena).nodes@;
            let value = crate::text::field(n[target.0].kind);
            &&& value.is_some() && value.unwrap()@ == text@
            &&& n == m.insert(target.0, crate::text::written(m[target.0], value.unwrap()))
            &&& crate::cursor::subtree_width(n, block) == crate::cursor::subtree_width(m, block)
            &&& forall|q: NodeId| #[trigger] crate::cursor::lookup(n, block, Some(q))
                == crate::cursor::lookup(m, block, Some(q))
        }),
{
    let ghost m = arena.nodes@;
    let at = resolve(arena, target, Ghost(block), Ghost(d));
    let ghost prior = changes@;
    let ghost after = text@;
    proof { assert(crate::text::fits(m, d, target, after.len())); }
    let result = crate::text::replace(arena, target, text, changes);
    assert!(result.is_ok());
    proof {
        let value = crate::text::field(arena.nodes@[target.0].kind).unwrap();
        assert(crate::text::recorded(at, crate::text::field(m[target.0].kind).unwrap()@,
            after, prior, changes@));
        write_preserves(m, d, roots, target, value);
        let n = m.insert(target.0, crate::text::written(m[target.0], value));
        width_after_write(m, n, d, block, target, Seq::empty(), seq![block], m.dom().len(), 0);
        assert forall|q: NodeId| #[trigger] crate::cursor::lookup(n, block, Some(q))
            == crate::cursor::lookup(m, block, Some(q)) by {
            hidden_offsets(m, n, d, block, Seq::empty(), target, seq![block], m.dom().len(), 0, q);
        }
    }
}

fn replace_on_path(
    arena: &mut Store<Node<crate::NodeKind>>, target: NodeId,
    text: String, cursor: TextBlockPosition, changes: &mut Vec<Change>, Ghost(history): Ghost<Seq<Sizes>>,
    Ghost(s): Ghost<Sizes>, Ghost(block): Ghost<NodeId>, Ghost(d): Ghost<Map<u64, nat>>,
    Ghost(roots): Ghost<Seq<NodeId>>,
) -> (r: Result<TextBlockPosition, NodeId>)
    requires
        old(arena).indexed(), forest(old(arena).nodes@, d), old(arena).nodes@.contains_key(target.0),
        roots_match(old(arena).nodes@, roots),
        nearest(old(arena).nodes@, d, target) == Some(block), exposed(old(arena).nodes@, d, target),
        history.len() == old(changes)@.len() + 1, history.last() == s,
        inside(history[0], cursor), s.contains_key(block),
        forall|i: int| 0 <= i < old(changes)@.len() ==>
            transition(history[i], #[trigger] old(changes)@[i], history[i+1]),
        crate::cursor::subtree_width(old(arena).nodes@, block) == s[block],
        crate::text::field(old(arena).nodes@[target.0].kind).is_some(),
        s[block] - crate::cursor::node_width(old(arena).nodes@[target.0].kind) + text@.len() <= usize::MAX,
    ensures
        old(changes)@.len() <= final(changes)@.len(),
        final(changes)@.take(old(changes)@.len() as int) == old(changes)@,
        final(arena).indexed(), final(arena).next_id == old(arena).next_id,
        forest(final(arena).nodes@, d), roots_match(final(arena).nodes@, roots),
        continued(history, final(changes)@, s.insert(block,
            (s[block] - crate::cursor::node_width(old(arena).nodes@[target.0].kind) + text@.len()) as usize)),
        same_tree(old(arena).nodes@, final(arena).nodes@),
        ({
            let n = final(arena).nodes@;
            let m = old(arena).nodes@;
            let value = crate::text::field(n[target.0].kind);
            &&& value.is_some() && value.unwrap()@ == text@
            &&& crate::cursor::subtree_width(n, block) ==
                s[block] - crate::cursor::node_width(m[target.0].kind) + text@.len()
            &&& n == m.insert(target.0, crate::text::written(m[target.0], value.unwrap()))
            &&& r.is_ok()
            &&& inside(s.insert(block, (s[block] - crate::cursor::node_width(m[target.0].kind)
                + text@.len()) as usize), r.unwrap())
        }),
{
    let ghost m = arena.nodes@;
    let at = resolve(arena, target, Ghost(block), Ghost(d));
    let ghost prior = changes@;
    let ghost after = text@;
    proof { assert(crate::text::fits(m, d, target, after.len())); }
    let result = crate::text::replace(arena, target, text, changes);
    assert!(result.is_ok());
    proof {
        let value = crate::text::field(arena.nodes@[target.0].kind).unwrap();
        assert(crate::text::recorded(at, crate::text::field(m[target.0].kind).unwrap()@,
            after, prior, changes@));
        write_preserves(m, d, roots, target, value);
        let n = m.insert(target.0, crate::text::written(m[target.0], value));
        width_after_write(m, n, d, block, target, Seq::empty(), seq![block], m.dom().len(), 0);
    }
    map_replacement(cursor, changes, Ghost(at.unwrap()),
        Ghost(crate::text::field(m[target.0].kind).unwrap()@), Ghost(after), Ghost(prior), Ghost(history), Ghost(s))
}
}

use crate::{
    forest::{children, forest, roots_match},
    join::{adjacent, are_adjacent, join_paragraphs},
    node::Node,
    store::Store,
};

verus! {
spec fn child_width(ids: Seq<NodeId>, units: spec_fn(NodeId) -> nat) -> nat
    decreases ids.len(),
{
    if ids.len() == 0 { 0 } else { units(ids[0]) + child_width(ids.drop_first(), units) }
}

proof fn combined_width(a: Seq<NodeId>, b: Seq<NodeId>, units: spec_fn(NodeId) -> nat)
    ensures child_width(a + b, units) == child_width(a, units) + child_width(b, units),
    decreases a.len(),
{
    if a.len() == 0 {
        assert(a + b =~= b);
    } else {
        assert((a + b).drop_first() =~= a.drop_first() + b);
        combined_width(a.drop_first(), b, units);
    }
}

fn join_cursor(
    arena: &mut Store<Node<crate::NodeKind>>, roots: &mut Vec<NodeId>,
    left: NodeId, right: NodeId, p: TextBlockPosition,
    Ghost(s): Ghost<Sizes>, Ghost(d): Ghost<Map<u64, nat>>,
    Ghost(units): Ghost<spec_fn(NodeId) -> nat>,
) -> (r: Option<TextBlockPosition>)
    requires
        old(arena).indexed(), forest(old(arena).nodes@, d),
        roots_match(old(arena).nodes@, old(roots)@),
        old(arena).nodes@.contains_key(left.0), old(arena).nodes@.contains_key(right.0),
        s.contains_key(left), s.contains_key(right),
        crate::cursor::subtree_width(old(arena).nodes@, left) == s[left],
        s[left] + s[right] <= usize::MAX, inside(s, p),
    ensures
        r.is_some() ==> child_width(children(final(arena).nodes@, left.0), units) ==
            child_width(children(old(arena).nodes@, left.0), units) +
            child_width(children(old(arena).nodes@, right.0), units),
        r.is_some() == adjacent(old(arena).nodes@, old(roots)@, left, right),
        r.is_none() ==> final(arena).nodes@ == old(arena).nodes@ && final(roots)@ == old(roots)@,
        r.is_some() ==> inside(s.remove(right).insert(left, (s[left] + s[right]) as usize), r.unwrap()),
        r.is_some() ==> r.unwrap() == (if p.block == right {
            TextBlockPosition { block: left, offset: (s[left] + p.offset) as usize, affinity: p.affinity }
        } else { p }),
{
    if !are_adjacent(arena, roots.as_slice(), left, right) {
        return None;
    }
    let offset = crate::cursor::length(arena, left);
    let mut changes = Vec::new();
    proof {
        combined_width(children(arena.nodes@, left.0), children(arena.nodes@, right.0), units);
    }
    join_paragraphs(arena, roots, left, right, offset, &mut changes);
    let ghost t = s.remove(right).insert(left, (offset + s[right]) as usize);
    let ghost states = seq![s, t];
    proof {
        assert forall|i: int| 0 <= i < changes.len() implies
            transition(states[i], #[trigger] changes@[i], states[i+1]) by {
            assert(i == 0);
        }
    }
    let result = mapped_position(changes.as_slice(), p, Ghost(states)).unwrap();
    proof { reveal_with_fuel(prefix, 2); }
    Some(result)
}
}

verus! {
type Walk = Seq<(NodeId, usize)>;

pub(crate) open spec fn width(nodes: Seq<(NodeId, usize)>) -> int
    decreases nodes.len(),
{
    if nodes.len() == 0 { 0 } else { nodes[0].1 + width(nodes.drop_first()) }
}

proof fn width_concat(a: Walk, b: Walk)
    ensures width(a + b) == width(a) + width(b),
    decreases a.len(),
{
    if a.len() == 0 {
        assert(a + b =~= b);
    } else {
        assert((a + b).drop_first() =~= a.drop_first() + b);
        width_concat(a.drop_first(), b);
    }
}

proof fn width_context(before: Walk, after: Walk, original: Walk, replacement: Walk)
    requires width(original) == width(replacement),
    ensures width(before + original + after) == width(before + replacement + after),
{
    width_concat(before, original);
    width_concat(before, replacement);
    width_concat(before + original, after);
    width_concat(before + replacement, after);
}

fn normalize_empty(id: NodeId, text: &str, Ghost(before): Ghost<Walk>, Ghost(after): Ghost<Walk>)
    -> (remove: bool)
    ensures remove ==> normalized_step(before + seq![(id, text@.len() as usize)] + after, before + after),
{
    let remove = crate::join::empty_text(text);
    proof {
        if remove {
            assert(local_change(before + seq![(id, 0usize)] + after, before + after,
                before, after, Rewrite::Drop(id)));
        }
    }
    remove
}

fn normalize_pair(
    left: NodeId, right: NodeId, text: &mut String, suffix: &str,
    Ghost(before): Ghost<Walk>, Ghost(after): Ghost<Walk>,
)
    requires old(text)@.len() + suffix@.len() <= usize::MAX,
    ensures
        final(text)@ == old(text)@ + suffix@,
        normalized_step(
            before + seq![(left, old(text)@.len() as usize), (right, suffix@.len() as usize)] + after,
            before + seq![(left, final(text)@.len() as usize)] + after),
{
    let ghost x = text@.len() as usize;
    let ghost y = suffix@.len() as usize;
    crate::join::append_text(text, suffix);
    proof {
        assert(local_change(
            before + seq![(left, x), (right, y)] + after,
            before + seq![(left, text@.len() as usize)] + after,
            before, after, Rewrite::Merge(left, x, right, y)));
    }
}
}

verus! {
// These rewrites describe the effect on a cursor walk. The tree traversal
// still has to establish that it produces exactly these local changes.
enum Rewrite {
    Drop(NodeId),
    Merge(NodeId, usize, NodeId, usize),
}

spec fn local_change(a: Walk, b: Walk, pre: Walk, post: Walk, edit: Rewrite) -> bool {
    match edit {
        Rewrite::Drop(id) => a == pre + seq![(id, 0usize)] + post && b == pre + post,
        Rewrite::Merge(l, x, r, y) =>
            x + y <= usize::MAX
            && a == pre + seq![(l, x), (r, y)] + post
            && b == pre + seq![(l, (x + y) as usize)] + post,
    }
}

spec fn normalized_step(a: Walk, b: Walk) -> bool {
    exists|pre: Walk, post: Walk, edit: Rewrite| local_change(a, b, pre, post, edit)
}

proof fn normalized_width(a: Walk, b: Walk)
    requires normalized_step(a, b),
    ensures width(a) == width(b),
{
    let (pre, post, edit) = choose|pre: Walk, post: Walk, edit: Rewrite| local_change(a, b, pre, post, edit);
    reveal_with_fuel(width, 3);
    match edit {
        Rewrite::Drop(id) => {
            assert(pre + Seq::empty() =~= pre);
            width_context(pre, post, seq![(id, 0usize)], Seq::empty());
        },
        Rewrite::Merge(l, x, r, y) => {
            width_context(pre, post, seq![(l, x), (r, y)], seq![(l, (x + y) as usize)]);
        },
    }
}

proof fn normalization_trace(walks: Seq<Walk>, i: int)
    requires
        0 <= i < walks.len(),
        forall|j: int| 0 <= j < i ==> normalized_step(#[trigger] walks[j], walks[j + 1]),
    ensures width(walks[0]) == width(walks[i]),
    decreases i,
{
    if i > 0 {
        normalization_trace(walks, i - 1);
        normalized_width(walks[i - 1], walks[i]);
    }
}
}

use crate::commit::{BlockSpan, commit};

verus! {
// A block can disappear with no cursor destination. This is a valid
// document transition even though some tracked positions cannot follow it.
spec fn staged_step(s: Sizes, change: Change, t: Sizes) -> bool {
    transition(s, change, t) || match change {
        Change::RemoveBlock { block, into: None } => t == s.remove(block),
        _ => false,
    }
}

spec fn staged_trace(cs: Seq<Change>, states: Seq<Sizes>) -> bool {
    &&& states.len() == cs.len() + 1
    &&& forall|i: int| 0 <= i < cs.len() ==>
        staged_step(states[i], #[trigger] cs[i], states[i+1])
}

proof fn mapped_prefix(cs: Seq<Change>, states: Seq<Sizes>, p: TextBlockPosition, n: int)
    requires
        staged_trace(cs, states), inside(states[0], p),
        0 <= n <= cs.len(), valid_through(cs, p, n),
    ensures inside(states[n], prefix(cs, p, n)),
    decreases n,
{
    if n > 0 {
        let i = n - 1;
        mapped_prefix(cs, states, p, i);
        let current = prefix(cs, p, i);
        assert(valid(current, cs[i]));
        if transition(states[i], cs[i], states[n]) {
            preserve(states[i], cs[i], states[n], current);
        } else {
            match cs[i] {
                Change::RemoveBlock { block, into: None } => {
                    assert(current.block != block);
                    assert(prefix(cs, p, n) == current);
                },
                _ => {},
            }
        }
    }
}

proof fn mapping_ready(cs: Seq<Change>, states: Seq<Sizes>, p: TextBlockPosition)
    requires staged_trace(cs, states), inside(states[0], p),
    ensures
        mappable(cs, p),
        admissible(cs, p) ==> inside(states.last(), prefix(cs, p, cs.len() as int)),
{
    assert forall|i: int| 0 <= i < cs.len() && valid_through(cs, p, i) implies
        #[trigger] valid(prefix(cs, p, i), cs[i]) || stranded(prefix(cs, p, i), cs[i]) by {
        mapped_prefix(cs, states, p, i);
        if transition(states[i], cs[i], states[i+1]) {
            preserve(states[i], cs[i], states[i+1], prefix(cs, p, i));
        }
    }
    if admissible(cs, p) { mapped_prefix(cs, states, p, cs.len() as int); }
}

fn commit_tracked<D>(
    document: &mut D, span: &mut BlockSpan, staged: D, changes: &[Change],
    Ghost(states): Ghost<Seq<Sizes>>,
) -> (r: Result<(), NodeId>)
    requires
        staged_trace(changes@, states),
        inside(states[0], old(span).anchor), inside(states[0], old(span).focus),
    ensures
        r.is_ok() == (admissible(changes@, old(span).anchor) && admissible(changes@, old(span).focus)),
        r.is_ok() ==> *final(document) == staged
            && inside(states.last(), final(span).anchor) && inside(states.last(), final(span).focus),
        r.is_err() ==> *final(document) == *old(document) && *final(span) == *old(span),
{
    proof {
        mapping_ready(changes@, states, span.anchor);
        mapping_ready(changes@, states, span.focus);
    }
    commit(document, Some(span), staged, changes)
}
}

verus! {
// Lift a per-edit staging invariant to every successful prefix. The
// invariant can include deferred changes that are only flushed at finish.
proof fn stage_invariant<S, E, X, F: Fn(S, E) -> Result<S, X>>(
    initial: S, edits: Seq<E>, apply: F, states: Seq<S>, inv: spec_fn(S) -> bool, i: int,
)
    requires
        crate::stage::prefix(initial, edits, apply, states), inv(initial),
        0 <= i < states.len(),
        forall|s: S, e: E, t: S| inv(s) && edits.contains(e)
            && #[trigger] apply.ensures((s, e), Ok(t)) ==> inv(t),
    ensures inv(states[i]),
    decreases i,
{
    if i > 0 {
        stage_invariant(initial, edits, apply, states, inv, i - 1);
        assert(edits.contains(edits[i-1]));
        assert(apply.ensures((states[i-1], edits[i-1]), Ok(states[i])));
    }
}

spec fn connects<D>(
    original: D, output: (D, Vec<Change>), sizes: spec_fn(D) -> Sizes, states: Seq<Sizes>,
) -> bool {
    &&& staged_trace(output.1@, states)
    &&& states[0] == sizes(original)
    &&& states.last() == sizes(output.0)
}

// Compose the production staging and tracked commit loops. Applying this
// theorem to an edit family requires its own invariant and finish proof.
fn tracked_batch<D, S, E, X, F: Fn(S, E) -> Result<S, X>, G: Fn(S) -> (D, Vec<Change>)>(
    document: &mut D, span: &mut BlockSpan, initial: S, edits: Vec<E>, apply: F, finish: G,
    Ghost(inv): Ghost<spec_fn(S) -> bool>, Ghost(sizes): Ghost<spec_fn(D) -> Sizes>,
) -> (r: Result<Result<(), NodeId>, X>)
    requires
        inv(initial),
        inside(sizes(*old(document)), old(span).anchor),
        inside(sizes(*old(document)), old(span).focus),
        forall|s: S, e: E| inv(s) && edits@.contains(e) ==> apply.requires((s, e)),
        forall|s: S, e: E, t: S| inv(s) && edits@.contains(e)
            && #[trigger] apply.ensures((s, e), Ok(t)) ==> inv(t),
        forall|s: S| inv(s) ==> finish.requires((s,)),
        forall|s: S, out: (D, Vec<Change>)| inv(s) && #[trigger] finish.ensures((s,), out) ==>
            exists|states: Seq<Sizes>| #[trigger] connects(*old(document), out, sizes, states),
    ensures
        match r {
            Err(_) | Ok(Err(_)) => *final(document) == *old(document) && *final(span) == *old(span),
            Ok(Ok(())) => inside(sizes(*final(document)), final(span).anchor)
                && inside(sizes(*final(document)), final(span).focus),
        },
{
    proof {
        assert forall|states: Seq<S>| #[trigger] crate::stage::prefix(initial, edits@, apply, states)
            implies if states.len() - 1 < edits.len() {
                apply.requires((states.last(), edits@[states.len() - 1]))
            } else { finish.requires((states.last(),)) } by {
            stage_invariant(initial, edits@, apply, states, inv, states.len() - 1);
            if states.len() - 1 < edits.len() { assert(edits@.contains(edits@[states.len() - 1])); }
        }
    }
    let result = crate::stage::run(initial, edits, apply, finish);
    let output = result?;
    proof {
        let path = choose|path: Seq<S>| #[trigger] crate::stage::completed(initial, edits@, apply, finish, path, result);
        stage_invariant(initial, edits@, apply, path, inv, path.len() - 1);
        assert(finish.ensures((path.last(),), output));
    }
    let ghost states = choose|states: Seq<Sizes>| #[trigger] connects(*document, output, sizes, states);
    Ok(commit_tracked(document, span, output.0, output.1.as_slice(), Ghost(states)))
}
}

use crate::{Document, Edit};

verus! {
pub(crate) open spec fn single_replace(es: Seq<Edit>) -> bool {
    es.len() == 1 && es[0] is ReplaceNodeText
}

pub(crate) open spec fn replacement_fits(doc: Document, e: Edit) -> bool {
    match e {
        Edit::ReplaceNodeText { node, text } => exists|d: Map<u64, nat>|
            #[trigger] crate::text::fits(doc.arena.nodes@, d, node, text@.len()),
        _ => false,
    }
}

pub(crate) open spec fn replaced<E>(
    before: Document, after: Document, e: Edit, result: Result<Vec<Change>, E>,
) -> bool {
    write_result(before, after, e, match result {
        Ok(cs) => Some(cs@),
        Err(_) => None,
    })
}

pub(crate) open spec fn write_result(
    before: Document, after: Document, e: Edit, result: Option<Seq<Change>>,
) -> bool {
    let m = before.arena.nodes@;
    let n = after.arena.nodes@;
    &&& after.blocks@ == before.blocks@
    &&& after.arena.indexed() && after.arena.next_id == before.arena.next_id
    &&& match e {
        Edit::ReplaceNodeText { node, text } => {
            &&& result.is_some() == (m.contains_key(node.0) && crate::text::field(m[node.0].kind).is_some())
            &&& match result {
                None => n == m,
                Some(cs) => {
                    let value = crate::text::field(n[node.0].kind);
                    &&& value.is_some() && value.unwrap()@ == text@
                    &&& n == m.insert(node.0, crate::text::written(m[node.0], value.unwrap()))
                    &&& same_tree(m, n) && roots_match(n, after.blocks@)
                    &&& forall|d: Map<u64, nat>| #[trigger] forest(m, d) ==>
                        forest(n, d) && crate::text::recorded(crate::offset::location(m, d, node),
                            crate::text::field(m[node.0].kind).unwrap()@, text@, seq![], cs)
                },
            }
        },
        _ => false,
    }
}
}

use crate::{wrapping::in_bounds, cursor::{subtree_width, node_width, pending_width, pending_offset}};

verus! {
proof fn hit_bound(
    m: Map<u64, Node<crate::NodeKind>>, stack: Seq<NodeId>, fuel: nat, target: NodeId, base: nat,
)
    ensures match pending_offset(m, stack, fuel, Some(target), base) {
        None => true,
        Some(at) => at + node_width(m[target.0].kind) <= base + pending_width(m, stack, fuel),
    },
    decreases fuel,
{
    if stack.len() > 0 && fuel > 0 {
        width_unfold(m, stack, fuel, target, base);
        if stack.last() != target {
            let k = m[stack.last().0].kind;
            hit_bound(m, crate::traversal::advance(m, stack, !crate::cursor::atomic(k)),
                (fuel-1) as nat, target, base + node_width(k));
        }
    }
}

pub(crate) open spec fn replacement_block(doc: Document, e: Edit, block: NodeId) -> bool {
    let m = doc.arena.nodes@;
    &&& m.contains_key(block.0) && crate::ancestor::is_block(m[block.0].kind)
    &&& subtree_width(m, block) <= usize::MAX
    &&& match e {
        Edit::ReplaceNodeText { node, text } => {
            &&& m.contains_key(node.0)
            &&& crate::text::field(m[node.0].kind).is_some()
            &&& exists|d: Map<u64, nat>| #[trigger] forest(m, d) && nearest(m, d, node) == Some(block)
            &&& subtree_width(m, block) - node_width(m[node.0].kind) + text@.len() <= usize::MAX
        },
        _ => false,
    }
}

pub(crate) proof fn block_fits(doc: Document, e: Edit, block: NodeId)
    requires replacement_block(doc, e, block),
    ensures replacement_fits(doc, e),
{
    let m = doc.arena.nodes@;
    if let Edit::ReplaceNodeText { node, text } = e {
        let d = choose|d: Map<u64, nat>| #[trigger] forest(m, d) && nearest(m, d, node) == Some(block);
        hit_bound(m, seq![block], m.dom().len(), node, 0);
        assert(crate::text::fits(m, d, node, text@.len()));
    }
}

pub(crate) proof fn endpoint_after_records(
    p: TextBlockPosition, at: TextBlockPosition, a: Seq<char>, b: Seq<char>,
    cs: Seq<Change>, len: usize,
)
    requires
        p.block == at.block, p.offset <= len, at.offset + a.len() <= len,
        len - a.len() + b.len() <= usize::MAX,
        crate::text::recorded(Some(at), a, b, seq![], cs),
    ensures
        admissible(cs, p), mappable(cs, p),
        prefix(cs, p, cs.len() as int).block == p.block,
        prefix(cs, p, cs.len() as int).offset <= len - a.len() + b.len(),
{
    hide(transition);
    hide(common_ends);
    hide(replacement_records);
    let s = Map::empty().insert(p.block, len);
    replacement_trace(at, a, b, seq![], cs, s);
    assert(cs.skip(0) =~= cs);
    let (start, suffix) = choose|start: usize, suffix: usize|
        #[trigger] replacement_steps(s, at, a, b, cs, start, suffix);
    let mid = s.insert(p.block, (len - a.len() + start + suffix) as usize);
    let end = s.insert(p.block, (len - a.len() + b.len()) as usize);
    let path = if a.len() > start + suffix { seq![s, mid] } else { seq![s] };
    let states = if b.len() > start + suffix { path.push(end) } else { path };
    assert(states.last() == end);
    assert forall|i: int| 0 <= i < cs.len() implies
        transition(states[i], #[trigger] cs[i], states[i+1]) by {
        assert(i == 0 || i == 1);
    }
    induct(cs, states, p, cs.len() as int);
}

pub(crate) proof fn replacement_affinity(
    p: TextBlockPosition, at: Option<TextBlockPosition>, a: Seq<char>, b: Seq<char>, cs: Seq<Change>,
)
    requires crate::text::recorded(at, a, b, seq![], cs),
    ensures prefix(cs, p, cs.len() as int).affinity == p.affinity,
{
    if let Some(pos) = at {
        let (start, suffix) = choose|start: usize, suffix: usize|
            #[trigger] common_ends(a, b, start as int, suffix as int)
            && cs == replacement_records(seq![], pos, start,
                (a.len() - start) as usize, (b.len() - start) as usize, suffix);
        assert(cs.len() <= 2);
        assert(cs.len() > 0 ==> !(cs[0] is InsertFragment));
        assert(cs.len() > 1 ==> !(cs[1] is InsertFragment));
    }
    reveal_with_fuel(prefix, 3);
}

// Cursor walks rooted at a text block expand only inline descendants.
// Every pending node therefore has the same nearest text block.
proof fn other_walk(
    m: Map<u64, Node<crate::NodeKind>>, d: Map<u64, nat>, block: NodeId, node: NodeId,
    stack: Seq<NodeId>, fuel: nat, base: nat,
)
    requires
        forest(m, d), crate::placement_invariant::valid(m),
        nearest(m, d, node) != Some(block),
        forall|x: NodeId| #[trigger] stack.contains(x) ==> m.contains_key(x.0)
            && nearest(m, d, x) == Some(block) && crate::wrapping::content(m[x.0].kind),
    ensures pending_offset(m, stack, fuel, Some(node), base).is_none(),
    decreases fuel,
{
    if stack.len() > 0 && fuel > 0 {
        let id = stack.last();
        assert(stack.contains(id));
        let kind = m[id.0].kind;
        let next = crate::traversal::advance(m, stack, !crate::cursor::atomic(kind));
        assert forall|x: NodeId| #[trigger] next.contains(x) implies m.contains_key(x.0)
            && nearest(m, d, x) == Some(block) && crate::wrapping::content(m[x.0].kind) by {
            let i = next.index_of(x);
            if i < stack.len() - 1 {
                assert(stack[i] == x);
                assert(stack.contains(x));
            } else {
                assert(children(m, id.0)[next.len()-1-i] == x);
                assert(children(m, id.0).contains(x));
                assert(crate::forest::edge(m, id.0, x, d));
                assert(crate::placement_invariant::allowed(m, d, Some(id), m[x.0].kind));
                assert(!crate::kind::block_kind(m[x.0].kind));
            }
        }
        other_walk(m, d, block, node, next, (fuel-1) as nat, base + node_width(kind));
    }
}

pub(crate) proof fn other_records(p: TextBlockPosition, at: TextBlockPosition,
    a: Seq<char>, b: Seq<char>, cs: Seq<Change>)
    requires p.block != at.block, at.offset + a.len() <= usize::MAX,
        crate::text::recorded(Some(at), a, b, seq![], cs),
    ensures admissible(cs, p), mappable(cs, p), prefix(cs, p, cs.len() as int) == p,
{
    let (start, suffix) = choose|start: usize, suffix: usize|
        #[trigger] common_ends(a, b, start as int, suffix as int)
        && cs == replacement_records(seq![], at, start,
            (a.len() - start) as usize, (b.len() - start) as usize, suffix);
    assert(cs.len() <= 2);
    assert forall|i: int| 0 <= i < cs.len() implies
        #[trigger] valid(p, cs[i]) && step(p, cs[i]) == (p.block, p.offset as int)
        && affinity(p, cs[i]) == p.affinity by {
        assert(i == 0 || i == 1);
    }
    reveal_with_fuel(prefix, 3);
    assert forall|i: int| 0 <= i < cs.len() implies #[trigger] valid(prefix(cs, p, i), cs[i]) by {
        assert(prefix(cs, p, i) == p);
    }
}

pub(crate) proof fn selected_endpoint(
    before: Document, after: Document, e: Edit, target: NodeId, p: TextBlockPosition, cs: Seq<Change>,
)
    requires crate::wrap::sound(before), replacement_block(before, e, target), write_result(before, after, e, Some(cs)),
        in_bounds(before, p),
    ensures admissible(cs, p), mappable(cs, p),
        in_bounds(after, prefix(cs, p, cs.len() as int)),
        prefix(cs, p, cs.len() as int).block == p.block,
        prefix(cs, p, cs.len() as int).affinity == p.affinity,
        p.block != target ==> prefix(cs, p, cs.len() as int) == p
            && subtree_width(before.arena.nodes@, p.block) == subtree_width(after.arena.nodes@, p.block),
{
    let m = before.arena.nodes@;
    let n = after.arena.nodes@;
    let block = p.block;
    if let Edit::ReplaceNodeText { node, text } = e {
        let d = choose|d: Map<u64, nat>| #[trigger] forest(m, d) && nearest(m, d, node) == Some(target);
        let a = crate::text::field(m[node.0].kind).unwrap()@;
        let loc = crate::offset::location(m, d, node);
        assert(crate::text::recorded(loc, a, text@, seq![], cs));
        replacement_affinity(p, loc, a, text@, cs);
        assert(crate::ancestor::is_block(n[block.0].kind));
        assert(node_width(n[node.0].kind) == text@.len());
        width_after_write(m, n, d, block, node, seq![], seq![block], m.dom().len(), 0);
        if block != target {
            assert forall|x: NodeId| #[trigger] seq![block].contains(x) implies x == block by {
                assert(seq![block][seq![block].index_of(x)] == block);
            }
            other_walk(m, d, block, node, seq![block], m.dom().len(), 0);
        }
        if let Some(at) = loc {
            hit_bound(m, seq![target], m.dom().len(), node, 0);
            if block == target {
                endpoint_after_records(p, at, a, text@, cs, subtree_width(m, block) as usize);
            } else {
                other_records(p, at, a, text@, cs);
            }
        } else {
            assert(cs.len() == 0);
        }
    }
}
}

verus! {
pub(crate) proof fn copy_block(a: Document, b: Document, edit: Edit, block: NodeId)
    requires crate::wrap::sound(a), crate::wrap::sound(b), crate::tree::same_nodes(a, b),
        crate::wrapping::unchanged(a.arena.nodes@, b.arena.nodes@), replacement_block(a, edit, block),
    ensures replacement_block(b, edit, block),
{
    let m = a.arena.nodes@;
    let n = b.arena.nodes@;
    if let Edit::ReplaceNodeText { node, .. } = edit {
        let d = choose|d: Map<u64, nat>| #[trigger] forest(m, d) && nearest(m, d, node) == Some(block);
        let e = choose|e: Map<u64, nat>| #[trigger] forest(n, e);
        assert(crate::initial::stable(a, b));
        crate::initial::same_block(a, b, d, e, node);
        assert(n.contains_key(node.0));
        crate::wrapping::widths(m, n, d, e, block);
    }
}
}

verus! {
// A returned change set can also be applied to positions outside the
// selection that initiated the edit.
pub(crate) open spec fn mapped_replacement(
    before: Document, after: Document, edit: Edit, cs: Seq<Change>, p: TextBlockPosition,
) -> bool {
    let end = prefix(cs, p, cs.len() as int);
    &&& admissible(cs, p) && mappable(cs, p)
    &&& in_bounds(after, end) && end.block == p.block && end.affinity == p.affinity
    &&& !replacement_block(before, edit, p.block) ==> end == p
        && subtree_width(before.arena.nodes@, p.block) == subtree_width(after.arena.nodes@, p.block)
}

pub(crate) proof fn replacement_log<E>(
    doc: Document, copy: Document, after: Document, edit: Edit, target: NodeId, cs: Vec<Change>,
)
    requires
        crate::wrap::sound(doc), crate::wrap::sound(copy),
        crate::wrapping::unchanged(doc.arena.nodes@, copy.arena.nodes@),
        replacement_block(doc, edit, target), replacement_block(copy, edit, target),
        replaced::<E>(copy, after, edit, Ok(cs)),
    ensures forall|p: TextBlockPosition| #[trigger] in_bounds(doc, p) ==>
        mapped_replacement(doc, after, edit, cs@, p),
{
    let m = doc.arena.nodes@;
    let n = copy.arena.nodes@;
    let d = choose|d: Map<u64, nat>| #[trigger] forest(m, d);
    let e = choose|e: Map<u64, nat>| #[trigger] forest(n, e);
    assert forall|p: TextBlockPosition| #[trigger] in_bounds(doc, p) implies
        mapped_replacement(doc, after, edit, cs@, p) by {
        crate::wrapping::widths(m, n, d, e, p.block);
        selected_endpoint(copy, after, edit, target, p, cs@);
    }
}
}

verus! {
pub(crate) proof fn direct_change_maps(a: Document, b: Document, at: TextBlockPosition, leaf: NodeId, change: Change, d: Map<u64, nat>)
    requires crate::wrap::sound(a), ({
        let m = a.arena.nodes@;
        let n = b.arena.nodes@;
        let id = leaf.0;
        &&& same_tree(m, n)
        &&& m.contains_key(id)
        &&& crate::ancestor::is_block(m[id].kind) == crate::ancestor::is_block(n[id].kind)
        &&& forest(m, d) && nearest(m, d, leaf) == Some(at.block)
        &&& crate::cursor::lookup(m, at.block, Some(leaf)) == Some(0nat)
        &&& crate::cursor::atomic(m[id].kind) && crate::cursor::atomic(n[id].kind)
        &&& match change {
            Change::Insert { block, offset, len } => block == at.block && offset == at.offset
                && node_width(n[id].kind) == node_width(m[id].kind) + len
                && subtree_width(m, at.block) + len <= usize::MAX,
            Change::Delete { block, start, end } => block == at.block
                && start <= end <= subtree_width(m, block)
                && node_width(n[id].kind) + (end - start) == node_width(m[id].kind),
            _ => false,
        }
        &&& forall|k: u64| k != id && m.contains_key(k) ==> #[trigger] n[k] == m[k]
    }),
    ensures crate::mixed::maps(a, b, seq![change]),
{
    let m = a.arena.nodes@;
    let n = b.arena.nodes@;
    let cs = seq![change];
    assert(m.dom().len() > 0);
    assert forall|p: TextBlockPosition| #[trigger] in_bounds(a, p) implies {
        let q = prefix(cs, p, cs.len() as int);
        &&& admissible(cs, p) && mappable(cs, p)
        &&& in_bounds(b, q) && q.block == p.block && q.affinity == p.affinity
    } by {
        let block = p.block;
        width_after_write(m, n, d, block, leaf, seq![], seq![block], m.dom().len(), 0);
        if block != at.block {
            assert forall|x: NodeId| #[trigger] seq![block].contains(x) implies x == block by {
                assert(seq![block][seq![block].index_of(x)] == block);
            }
            other_walk(m, d, block, leaf, seq![block], m.dom().len(), 0);
        } else {
            assert(pending_offset(m, seq![block], m.dom().len(), Some(leaf), 0).is_some());
        }
        reveal_with_fuel(prefix, 2);
        assert(valid(p, cs[0]));
    }
}
}
