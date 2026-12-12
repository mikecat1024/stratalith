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

fn replacement_trace(
    location: TextBlockPosition, before: &mut String, after: String, Ghost(s): Ghost<Sizes>,
) -> (changes: Vec<Change>)
    requires
        s.contains_key(location.block),
        location.offset + old(before)@.len() <= s[location.block],
        s[location.block] - old(before)@.len() + after@.len() <= usize::MAX,
    ensures
        final(before)@ == after@,
        exists|p: usize, suffix: usize| #[trigger] replacement_steps(
            s, location, old(before)@, final(before)@, changes@, p, suffix,
        ),
{
    hide(replacement_steps);
    hide(common_ends);
    let mut changes = Vec::new();
    let ghost original = before@;
    replace_text(Some(location), before, after, &mut changes);
    proof {
        let a = original;
        let b = before@;
        let (p, suffix) = choose|p: usize, suffix: usize|
            #[trigger] common_ends(a, b, p as int, suffix as int)
            && changes@ == replacement_records(
                Seq::empty(), location, p, (a.len() - p) as usize,
                (b.len() - p) as usize, suffix,
            );
        replacement_records_to_steps(s, location, a, b, changes@, p, suffix);
    }
    changes
}
}

verus! {
fn map_replacement(
    location: TextBlockPosition, before: &mut String, after: String,
    cursor: TextBlockPosition, Ghost(s): Ghost<Sizes>,
) -> (r: Result<TextBlockPosition, NodeId>)
    requires
        inside(s, cursor),
        s.contains_key(location.block),
        location.offset + old(before)@.len() <= s[location.block],
        s[location.block] - old(before)@.len() + after@.len() <= usize::MAX,
    ensures
        final(before)@ == after@,
        r.is_ok(),
        inside(s.insert(location.block,
            (s[location.block] - old(before)@.len() + after@.len()) as usize), r.unwrap()),
{
    hide(transition);
    hide(common_ends);
    let ghost original = before@;
    let changes = replacement_trace(location, before, after, Ghost(s));
    let ghost states = {
        let (p, suffix) = choose|p: usize, suffix: usize| #[trigger] replacement_steps(
            s, location, original, before@, changes@, p, suffix,
        );
        let id = location.block;
        let mid = s.insert(id, (s[id] - original.len() + p + suffix) as usize);
        let end = s.insert(id, (s[id] - original.len() + before@.len()) as usize);
        let path = if original.len() > p + suffix { seq![s, mid] } else { seq![s] };
        if before@.len() > p + suffix { path.push(end) } else { path }
    };
    proof {
        assert forall|i: int| 0 <= i < changes.len() implies
            transition(states[i], #[trigger] changes@[i], states[i+1]) by {
            assert(i == 0 || i == 1);
        }
    }
    mapped_position(changes.as_slice(), cursor, Ghost(states))
}
}

use crate::offset::{locate, offset_in_walk, width};
use vstd::std_specs::iter::IteratorSpec;

verus! {
// The caller omits the target's own width from the traversal. The mutable
// field supplies that width, in scalars, before and after the write.
fn replace_in_walk<I: Iterator<Item = (NodeId, usize)>>(
    block: NodeId, target: NodeId, visits: I, limit: usize,
    field: &mut String, text: String, cursor: TextBlockPosition, Ghost(s): Ghost<Sizes>,
) -> (r: Result<TextBlockPosition, NodeId>)
    requires
        visits.obeys_prophetic_iter_laws(),
        visits.remaining().len() <= limit,
        locate(visits.remaining(), target).is_some(),
        inside(s, cursor),
        s.contains_key(block),
        width(visits.remaining()) + old(field)@.len() == s[block],
        width(visits.remaining()) + text@.len() <= usize::MAX,
    ensures
        final(field)@ == text@,
        r.is_ok(),
        inside(s.insert(block, (width(visits.remaining()) + text@.len()) as usize), r.unwrap()),
{
    let at = offset_in_walk(block, target, visits, limit).unwrap();
    map_replacement(at, field, text, cursor, Ghost(s))
}
}

use crate::ancestor::{lookup, nearest, nearest_block, stable};

verus! {
type ParentLink = (Option<NodeId>, bool);

// A path ends at the first text block. It need not reach the document root.
#[verifier::prophetic]
spec fn block_path<F: Fn(NodeId) -> Option<ParentLink>>(
    get: F, path: Seq<NodeId>,
) -> bool {
    &&& path.len() > 0
    &&& lookup(get, path.last()).is_some()
    &&& lookup(get, path.last()).unwrap().1
    &&& forall|j: int| 0 <= j < path.len() - 1 ==>
        lookup(get, #[trigger] path[j]) == Some((Some(path[j + 1]), false))
}

proof fn path_result<F: Fn(NodeId) -> Option<ParentLink>>(
    get: F, path: Seq<NodeId>, i: int, fuel: nat,
)
    requires block_path(get, path), 0 <= i < path.len(), path.len() - i <= fuel,
    ensures nearest(get, path[i], lookup(get, path[i]).unwrap(), fuel) == Some(path.last()),
    decreases fuel,
{
    if i == path.len() - 1 {
        assert(path[i] == path.last());
    } else {
        path_result(get, path, i + 1, (fuel - 1) as nat);
        if i + 1 == path.len() - 1 {
            assert(path[i + 1] == path.last());
        }
    }
}

// A repeated ID would force the same parent chain to reach a block
// at two different depths, contradicting the first-block condition.
proof fn distinct_ancestors<F: Fn(NodeId) -> Option<ParentLink>>(
    get: F, path: Seq<NodeId>, i: int, j: int,
)
    requires block_path(get, path), 0 <= i < j < path.len(),
    ensures path[i] != path[j],
    decreases path.len() - j,
{
    if path[i] == path[j] {
        if j == path.len() - 1 {
            assert(path[j] == path.last());
        } else {
            distinct_ancestors(get, path, i + 1, j + 1);
        }
    }
}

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

proof fn path_bound<F: Fn(NodeId) -> Option<ParentLink>>(
    get: F, path: Seq<NodeId>, live: Set<u64>,
)
    requires block_path(get, path), keys(path).to_set().subset_of(live),
    ensures path.len() <= live.len(),
{
    assert forall|i: int, j: int| 0 <= i < j < path.len()
        implies #[trigger] path[i] != #[trigger] path[j] by {
        distinct_ancestors(get, path, i, j);
    }
    live_bound(path, live);
}

pub(crate) open spec fn ids(visits: Seq<(NodeId, usize)>) -> Seq<NodeId> {
    visits.map_values(|entry: (NodeId, usize)| entry.0)
}

proof fn visit_bound(visits: Seq<(NodeId, usize)>, live: Set<u64>)
    requires ids(visits).no_duplicates(), keys(ids(visits)).to_set().subset_of(live),
    ensures visits.len() <= live.len(),
{
    live_bound(ids(visits), live);
}

proof fn visited_target(visits: Seq<(NodeId, usize)>, target: NodeId)
    requires ids(visits).contains(target),
    ensures locate(visits, target).is_some(),
    decreases visits.len(),
{
    let i = choose|i: int| 0 <= i < visits.len() && ids(visits)[i] == target;
    if visits[0].0 != target {
        assert(ids(visits.drop_first())[i - 1] == target);
        visited_target(visits.drop_first(), target);
    }
}

fn replace_on_path<F: Fn(NodeId) -> Option<ParentLink>, I: Iterator<Item = (NodeId, usize)>>(
    target: NodeId, first: ParentLink, get: F, visits: I, limit: usize,
    field: &mut String, text: String, cursor: TextBlockPosition,
    Ghost(s): Ghost<Sizes>, Ghost(path): Ghost<Seq<NodeId>>, Ghost(live): Ghost<Set<u64>>,
) -> (r: Result<TextBlockPosition, NodeId>)
    requires
        stable(get), block_path(get, path),
        live.len() == limit, keys(path).to_set().subset_of(live),
        path[0] == target, lookup(get, target) == Some(first),
        visits.obeys_prophetic_iter_laws(),
        ids(visits.remaining()).no_duplicates(),
        keys(ids(visits.remaining())).to_set().subset_of(live),
        ids(visits.remaining()).contains(target),
        inside(s, cursor), s.contains_key(path.last()),
        width(visits.remaining()) + old(field)@.len() == s[path.last()],
        width(visits.remaining()) + text@.len() <= usize::MAX,
    ensures
        final(field)@ == text@, r.is_ok(),
        inside(s.insert(path.last(), (width(visits.remaining()) + text@.len()) as usize), r.unwrap()),
{
    proof {
        visit_bound(visits.remaining(), live);
        visited_target(visits.remaining(), target);
        path_bound(get, path, live);
        path_result(get, path, 0, limit as nat);
    }
    let block = nearest_block(target, first, limit, get).unwrap();
    replace_in_walk(block, target, visits, limit, field, text, cursor, Ghost(s))
}
}

verus! {
// Derive both traversal limits and target visibility from the same arena.
fn arena_path_bounds<T, F: Fn(NodeId) -> Option<ParentLink>>(
    arena: &crate::store::Store<T>, target: NodeId,
    Ghost(get): Ghost<F>, Ghost(path): Ghost<Seq<NodeId>>,
    Ghost(visits): Ghost<Seq<(NodeId, usize)>>,
) -> (limit: usize)
    requires
        arena.valid(), block_path(get, path), path[0] == target,
        keys(path).to_set().subset_of(arena.nodes@.dom()),
        ids(visits).no_duplicates(),
        keys(ids(visits)).to_set().subset_of(arena.nodes@.dom()),
    ensures
        limit == arena.nodes@.dom().len(),
        path.len() <= limit, visits.len() <= limit,
        arena.nodes@.contains_key(target.0),
{
    proof {
        path_bound(get, path, arena.nodes@.dom());
        visit_bound(visits, arena.nodes@.dom());
        assert(keys(path)[0] == target.0);
        keys(path).to_set_ensures();
    }
    let node = arena.get(target);
    assert(node.is_some());
    arena.len()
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

fn join_cursor<K, I: Iterator<Item = (NodeId, usize)>>(
    arena: &mut Store<Node<K>>, roots: &mut Vec<NodeId>,
    left: NodeId, right: NodeId, visits: I, p: TextBlockPosition,
    Ghost(s): Ghost<Sizes>, Ghost(d): Ghost<Map<u64, nat>>,
    Ghost(stacks): Ghost<Seq<Seq<NodeId>>>, Ghost(choices): Ghost<Seq<bool>>,
    Ghost(units): Ghost<spec_fn(NodeId) -> nat>,
) -> (r: Option<TextBlockPosition>)
    requires
        old(arena).indexed(), forest(old(arena).nodes@, d),
        roots_match(old(arena).nodes@, old(roots)@),
        old(arena).nodes@.contains_key(left.0), old(arena).nodes@.contains_key(right.0),
        s.contains_key(left), s.contains_key(right),
        crate::traversal::follows(old(arena).nodes@, left, ids(visits.remaining()), stacks, choices),
        visits.obeys_prophetic_iter_laws(), width(visits.remaining()) == s[left],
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
    let limit = arena.len();
    proof {
        let nodes = ids(visits.remaining());
        crate::traversal::unique(arena.nodes@, d, left, nodes, stacks, choices);
        assert forall|k: u64| #[trigger] keys(nodes).to_set().contains(k) implies arena.nodes@.contains_key(k) by {
            keys(nodes).to_set_ensures();
            let i = keys(nodes).index_of(k);
            assert(nodes[i].0 == k);
            assert(nodes.contains(nodes[i]));
        }
        visit_bound(visits.remaining(), arena.nodes@.dom());
    }
    let offset = crate::offset::width_in_walk(visits);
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
