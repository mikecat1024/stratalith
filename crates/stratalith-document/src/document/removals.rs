use super::id::NodeId;
use crate::remap::{self, Affinity, Change, TextBlockPosition};
use std::collections::HashMap;
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, std_specs::{hash::*, iter::IteratorSpec}};

// Keep the first snapshot in encounter order. The map is only an index,
// so its iteration order never affects the public change sequence.
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
pub(crate) struct Pending {
    pub(super) starts: HashMap<u64, usize>,
    pub(super) snapshots: Vec<(NodeId, String)>,
}

#[cfg(verus_keep_ghost)]
verus! {
broadcast use vstd::std_specs::hash::group_hash_axioms;

impl Pending {
    pub(super) open spec fn valid(&self) -> bool {
        &&& hash_map_inv(&self.starts)
        &&& forall|k: u64| #[trigger] self.starts@.contains_key(k) ==
            (exists|i: int| 0 <= i < self.snapshots.len() && #[trigger] self.snapshots@[i].0.0 == k)
        &&& forall|i: int, j: int| 0 <= i < j < self.snapshots.len() ==>
            #[trigger] self.snapshots@[i].0 != #[trigger] self.snapshots@[j].0
    }
}

pub(super) open spec fn keep(starts: Map<u64, usize>, c: Change, i: int) -> bool {
    match c {
        Change::Insert { block, .. } | Change::Delete { block, .. } =>
            !starts.contains_key(block.0) || i < starts[block.0],
        _ => true,
    }
}

pub(super) open spec fn retained(starts: Map<u64, usize>, cs: Seq<Change>, n: int) -> Seq<Change>
    decreases n,
{
    if n <= 0 { Seq::empty() }
    else {
        let prior = retained(starts, cs, n - 1);
        if keep(starts, cs[n-1], n-1) { prior.push(cs[n-1]) } else { prior }
    }
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.bounded(0), r.starts@.len() == 0, r.snapshots@.len() == 0,
))]
pub(crate) fn empty() -> Pending {
    Pending { starts: HashMap::new(), snapshots: Vec::new() }
}

impl Pending {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r == (self.snapshots@.len() == 0),
    ))]
    pub(super) fn is_empty(&self) -> bool {
        self.snapshots.is_empty()
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.valid(),
        ensures r == self.starts@.contains_key(id.0),
    ))]
    fn contains(&self, id: NodeId) -> bool {
        self.starts.contains_key(&id.0)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires old(self).valid(), readable(*arena), live_block(arena.nodes@, id),
        ensures
            final(self).valid(),
            if old(self).starts@.contains_key(id.0) {
                final(self).starts@ == old(self).starts@ && final(self).snapshots@ == old(self).snapshots@
            } else {
                &&& final(self).starts@ == old(self).starts@.insert(id.0, index)
                &&& restored_text(arena.nodes@, id, final(self).snapshots@.last().1)
                &&& final(self).snapshots@ == old(self).snapshots@.push((id, final(self).snapshots@.last().1))
            },
    ))]
    fn remember(&mut self, id: NodeId, index: usize, arena: &Store<Node<NodeKind>>) {
        if !self.contains(id) {
            self.capture(id, index, cursor::snapshot(arena, id));
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires old(self).valid(), !old(self).starts@.contains_key(id.0),
        ensures
            final(self).valid(),
            final(self).starts@ == old(self).starts@.insert(id.0, index),
            final(self).snapshots@ == old(self).snapshots@.push((id, text)),
    ))]
    fn capture(&mut self, id: NodeId, index: usize, text: String) {
        self.starts.insert(id.0, index);
        self.snapshots.push((id, text));
        #[cfg(verus_keep_ghost)]
        proof! {
            let old_list = old(self).snapshots@;
            let list = self.snapshots@;
            assert forall|k: u64| #[trigger] self.starts@.contains_key(k) ==
                (exists|i: int| 0 <= i < list.len() && #[trigger] list[i].0.0 == k) by {
                if k == id.0 {
                    assert(list[old_list.len() as int].0.0 == k);
                } else if old(self).starts@.contains_key(k) {
                    let i = choose|i: int| 0 <= i < old_list.len() && #[trigger] old_list[i].0.0 == k;
                    assert(list[i].0.0 == k);
                } else {
                    assert forall|i: int| 0 <= i < list.len() implies #[trigger] list[i].0.0 != k by {
                        if i < old_list.len() { assert(old_list[i].0.0 != k); }
                    }
                }
            }
            assert forall|i: int, j: int| 0 <= i < j < list.len() implies
                #[trigger] list[i].0 != #[trigger] list[j].0 by {
                if j == old_list.len() { assert(old_list[i].0.0 != id.0); }
                else { assert(old_list[i].0 != old_list[j].0); }
            }
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.valid(),
        ensures r == keep(self.starts@, *change, index as int),
    ))]
    fn keep(&self, change: &Change, index: usize) -> bool {
        match change {
            Change::Insert { block, .. } | Change::Delete { block, .. } => {
                match self.starts.get(&block.0) {
                    None => true,
                    Some(start) => index < *start,
                }
            }
            _ => true,
        }
    }

    // Read indices refer to the original buffer even after earlier drops.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires self.valid(),
        ensures final(changes)@ == retained(self.starts@, old(changes)@, old(changes)@.len() as int),
    ))]
    fn filter(&self, changes: &mut Vec<Change>) {
        let mut read = 0usize;
        let mut write = 0usize;
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                self.valid(), write <= read <= changes.len(), changes.len() == old(changes)@.len(),
                changes@.take(write as int) == retained(self.starts@, old(changes)@, read as int),
                forall|i: int| read <= i < changes.len() ==> #[trigger] changes@[i] == old(changes)@[i],
            decreases changes.len() - read,
        ))]
        while read < changes.len() {
            if self.keep(&changes[read], read) {
                if write != read {
                    changes.swap(write, read);
                }
                write += 1;
            }
            read += 1;
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(changes@.take(write as int) =~= retained(self.starts@, old(changes)@, read as int));
            }
        }
        changes.truncate(write);
    }
}

impl Pending {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).valid(),
        ensures final(self).valid(), final(self).snapshots@.len() == 0,
            r@ == old(self).snapshots@,
    ))]
    fn take(&mut self) -> Vec<(NodeId, String)> {
        self.starts.clear();
        let mut snapshots = Vec::new();
        std::mem::swap(&mut self.snapshots, &mut snapshots);
        snapshots
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures r.block == block, r.offset == 0, r.affinity == Affinity::Downstream,
))]
pub(super) fn start(block: NodeId) -> TextBlockPosition {
    TextBlockPosition { block, offset: 0, affinity: Affinity::Downstream }
}

#[cfg_attr(verus_keep_ghost, verus_spec(
    ensures match restored {
        Some(after) => {
            let at = TextBlockPosition { block, offset: 0, affinity: Affinity::Downstream };
            &&& before@.len() <= usize::MAX
            &&& crate::text::recorded(Some(at), before@, after@, old(changes)@, final(changes)@)
            &&& final(deleted)@ == old(deleted)@
        },
        None => final(changes)@ == old(changes)@
            && final(deleted)@ == old(deleted)@.push(Change::RemoveBlock { block, into: fallback }),
    },
))]
fn record(
    block: NodeId,
    before: &str,
    restored: Option<&str>,
    fallback: Option<TextBlockPosition>,
    changes: &mut Vec<Change>,
    deleted: &mut Vec<Change>,
) {
    if let Some(after) = restored {
        remap::record_position_changes_for_text_replacement(start(block), before, after, changes);
    } else {
        deleted.push(Change::RemoveBlock { block, into: fallback });
    }
}

#[cfg(verus_keep_ghost)]
verus! {
pub(super) open spec fn live_block(m: Map<u64, Node<NodeKind>>, id: NodeId) -> bool {
    m.contains_key(id.0) && destination(m[id.0].kind)
}

pub(super) open spec fn readable(arena: Store<Node<NodeKind>>) -> bool {
    &&& arena.indexed()
    &&& exists|d: Map<u64, nat>| #[trigger] forest(arena.nodes@, d)
    &&& forall|id: NodeId| #[trigger] live_block(arena.nodes@, id) ==>
        cursor::subtree_width(arena.nodes@, id) <= usize::MAX
}

pub(super) open spec fn restored_text(
    m: Map<u64, Node<NodeKind>>, id: NodeId, text: String,
) -> bool {
    &&& live_block(m, id)
    &&& text@.len() == cursor::subtree_width(m, id)
    &&& exists|seen: Seq<NodeId>, stacks: Seq<Seq<NodeId>>, choices: Seq<bool>|
        #[trigger] cursor::finished(m, id, text@.len() as usize, seen, stacks, choices)
        && text@ == cursor::rendered(m, seen)
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires readable(*arena),
    ensures r.is_some() == live_block(arena.nodes@, id),
        r.is_some() ==> restored_text(arena.nodes@, id, r.unwrap()),
))]
fn restored_snapshot(arena: &Store<Node<NodeKind>>, id: NodeId) -> Option<String> {
    let node = arena.get(id)?;
    if node.kind.is_text_block() {
        #[cfg(verus_keep_ghost)]
        proof! { assert(live_block(arena.nodes@, id)); }
        Some(cursor::snapshot(arena, id))
    } else {
        None
    }
}

#[cfg(verus_keep_ghost)]
verus! {
pub(super) open spec fn batch(
    snapshots: Seq<(NodeId, String)>, m: Map<u64, Node<NodeKind>>, fallback: Option<TextBlockPosition>,
    initial: Seq<Change>, updates: Seq<Seq<Change>>, deletions: Seq<Seq<Change>>,
) -> bool {
    &&& 1 <= updates.len() <= snapshots.len() + 1
    &&& deletions.len() == updates.len()
    &&& updates[0] == initial && deletions[0] == Seq::<Change>::empty()
    &&& forall|i: int| 0 <= i < updates.len() - 1 ==> {
        let (block, before) = #[trigger] snapshots[i];
        let at = TextBlockPosition { block, offset: 0, affinity: Affinity::Downstream };
        ||| (!live_block(m, block)
            && updates[i+1] == updates[i]
            && deletions[i+1] == deletions[i].push(Change::RemoveBlock { block, into: fallback }))
        ||| (exists|after: String| #[trigger] restored_text(m, block, after)
            && crate::text::recorded(Some(at), before@, after@, updates[i], updates[i+1])
            && before@.len() <= usize::MAX
            && deletions[i+1] == deletions[i])
    }
}
}

impl Pending {
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires old(self).valid(), readable(*arena),
        ensures
            final(self).valid(), final(self).snapshots@.len() == 0,
            exists|updates: Seq<Seq<Change>>, deletions: Seq<Seq<Change>>|
                #[trigger] batch(old(self).snapshots@, arena.nodes@, fallback,
                    retained(old(self).starts@, old(changes)@, old(changes)@.len() as int), updates, deletions)
                && updates.len() == old(self).snapshots@.len() + 1
                && final(changes)@ == updates.last() + deletions.last(),
    ))]
    fn finish(
        &mut self,
        changes: &mut Vec<Change>,
        fallback: Option<TextBlockPosition>,
        arena: &Store<Node<NodeKind>>,
    ) {
        self.filter(changes);
        let mut deleted = Vec::new();
        let snapshots = self.take();
        let mut iter = snapshots.into_iter();
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost initial = changes@;
            let ghost mut updates = seq![initial];
            let ghost mut deletions = seq![deleted@];
            let ghost mut left = snapshots@.len() as int;
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                self.valid(), self.snapshots@.len() == 0, snapshots@ == old(self).snapshots@,
                initial == retained(old(self).starts@, old(changes)@, old(changes)@.len() as int),
                iter.obeys_prophetic_iter_laws(),
                left == snapshots@.len() + 1 - updates.len(),
                iter.remaining() == snapshots@.skip(updates.len() - 1),
                batch(snapshots@, arena.nodes@, fallback, initial, updates, deletions),
                changes@ == updates.last(), deleted@ == deletions.last(),
                readable(*arena),
            decreases left,
        ))]
        loop {
            let Some((block, before)) = iter.next() else {
                changes.append(&mut deleted);
                return;
            };
            let restored = restored_snapshot(arena, block);
            let after = match &restored {
                Some(s) => Some(s.as_str()),
                None => None,
            };
            record(block, &before, after, fallback, changes, &mut deleted);
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(iter.remaining() =~= snapshots@.skip(updates.len() as int));
                updates = updates.push(changes@);
                deletions = deletions.push(deleted@);
                left = left - 1;
            }
        }
    }
}

use super::{cursor, node::Node, store::Store, walk};
use crate::kind::NodeKind;
#[cfg(verus_keep_ghost)]
use crate::{forest::{forest, roots_match}, traversal::{advance, extend, follows, top_live}};

#[cfg(verus_keep_ghost)]
verus! {
pub(super) open spec fn destination(kind: NodeKind) -> bool {
    matches!(kind, NodeKind::Paragraph(_) | NodeKind::Heading(_) | NodeKind::CodeBlock(_))
}

pub(super) open spec fn first(
    m: Map<u64, Node<NodeKind>>, stack: Seq<NodeId>, fuel: nat,
) -> Option<NodeId>
    decreases fuel,
{
    if stack.len() == 0 || fuel == 0 { None }
    else if destination(m[stack.last().0].kind) { Some(stack.last()) }
    else { first(m, advance(m, stack, true), (fuel - 1) as nat) }
}

pub(super) open spec fn in_root(m: Map<u64, Node<NodeKind>>, root: NodeId) -> Option<NodeId> {
    first(m, seq![root], m.dom().len())
}
pub(super) open spec fn chosen(
    m: Map<u64, Node<NodeKind>>, roots: Seq<NodeId>, r: Option<TextBlockPosition>,
) -> bool {
    match r {
        None => forall|i: int| 0 <= i < roots.len() ==>
            #[trigger] in_root(m, roots[i]).is_none(),
        Some(p) => {
            &&& p.offset == 0 && p.affinity == Affinity::Downstream
            &&& m.contains_key(p.block.0) && destination(m[p.block.0].kind)
            &&& exists|i: int| 0 <= i < roots.len()
                && #[trigger] in_root(m, roots[i]) == Some(p.block)
                && forall|j: int| 0 <= j < i ==> #[trigger] in_root(m, roots[j]).is_none()
        },
    }
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        arena.indexed(), roots_match(arena.nodes@, roots@),
        exists|d: Map<u64, nat>| #[trigger] forest(arena.nodes@, d),
    ensures chosen(arena.nodes@, roots@, r),
))]
fn fallback(
    arena: &Store<Node<NodeKind>>,
    roots: &[NodeId],
) -> Option<TextBlockPosition> {
    let mut stack = Vec::new();
    let mut i = 0;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost m = arena.nodes@;
        let ghost d = choose|d: Map<u64, nat>| #[trigger] forest(m, d);
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            arena.indexed(), arena.nodes@ == m, forest(m, d), roots_match(m, roots@),
            i <= roots.len(), stack@.len() == 0,
            forall|j: int| 0 <= j < i ==> #[trigger] in_root(m, roots@[j]).is_none(),
        decreases roots.len() - i,
    ))]
    while i < roots.len() {
        let root = roots[i];
        stack.push(root);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost mut seen = Seq::<NodeId>::empty();
            let ghost mut stacks = seq![stack@];
            let ghost mut choices = Seq::<bool>::empty();
        }
        #[cfg(verus_keep_ghost)]
        proof! { assert(roots@.contains(root)); assert(stack@ =~= seq![root]); }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                arena.indexed(), arena.nodes@ == m, forest(m, d), roots_match(m, roots@),
                i < roots.len(), roots@[i as int] == root, m.contains_key(root.0),
                forall|j: int| 0 <= j < i ==> #[trigger] in_root(m, roots@[j]).is_none(),
                follows(m, root, seen, stacks, choices), stacks.last() == stack@,
                in_root(m, root) == first(m, stack@, (m.dom().len() - seen.len()) as nat),
            decreases m.dom().len() - seen.len(),
        ))]
        while !stack.is_empty() {
            #[cfg(verus_keep_ghost)]
            proof! { top_live(m, d, root, seen, stacks, choices); }
            let node = walk::pop_live(arena, &mut stack).expect("nonempty fallback stack");
            if node.kind.is_text_block() {
                #[cfg(verus_keep_ghost)]
                proof! { assert(in_root(m, roots@[i as int]) == Some(node.id)); }
                return Some(start(node.id));
            }
            walk::descend(&mut stack, &node.children);
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(stack@ == advance(m, stacks.last(), true));
                extend(m, root, seen, stacks, choices, stack@, true);
                seen = seen.push(stacks.last().last());
                stacks = stacks.push(stack@);
                choices = choices.push(true);
            }
        }
        #[cfg(verus_keep_ghost)]
        proof! { assert(in_root(m, roots@[i as int]).is_none()); }
        i += 1;
    }
    None
}

#[cfg(verus_keep_ghost)]
verus! {
pub(super) open spec fn finalized(
    doc: crate::Document, pending: Pending, prior: Seq<Change>, result: Seq<Change>,
) -> bool {
    if pending.snapshots@.len() == 0 {
        result == prior
    } else {
        exists|at: Option<TextBlockPosition>, updates: Seq<Seq<Change>>, deletions: Seq<Seq<Change>>|
            chosen(doc.arena.nodes@, doc.blocks@, at)
            && #[trigger] batch(pending.snapshots@, doc.arena.nodes@, at,
                retained(pending.starts@, prior, prior.len() as int), updates, deletions)
            && updates.len() == pending.snapshots@.len() + 1
            && result == updates.last() + deletions.last()
    }
}
}

impl Pending {
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires old(self).valid(), roots_match(doc.arena.nodes@, doc.blocks@),
            old(self).snapshots@.len() > 0 ==> readable(doc.arena),
        ensures
            final(self).valid(), final(self).snapshots@.len() == 0,
            finalized(*doc, *old(self), old(changes)@, final(changes)@),
    ))]
    pub(crate) fn finalize(&mut self, changes: &mut Vec<Change>, doc: &crate::Document) {
        if self.is_empty() {
            return;
        }
        // Replaying inserts into a restored block would move its old caret twice.
        self.finish(changes, fallback(&doc.arena, &doc.blocks), &doc.arena);
    }
}

#[cfg(verus_keep_ghost)]
verus! {
// Skip blocks recorded by earlier cuts, retaining their first snapshots.
// Newly captured blocks follow the subtree walk, regardless of map order.
pub(super) open spec fn capture_order(
    m: Map<u64, Node<NodeKind>>, initial: Pending, current: Pending, seen: Seq<NodeId>,
) -> bool {
    let start = initial.snapshots@.len();
    let ids = seen.filter(|id: NodeId| live_block(m, id) && !initial.starts@.contains_key(id.0));
    &&& current.snapshots@.len() == start + ids.len()
    &&& forall|i: int| 0 <= i < ids.len() ==> current.snapshots@[start + i].0 == #[trigger] ids[i]
}

proof fn capture_step(
    m: Map<u64, Node<NodeKind>>, initial: Pending, prior: Pending, current: Pending,
    seen: Seq<NodeId>, id: NodeId,
)
    requires
        capture_order(m, initial, prior, seen),
        if live_block(m, id) && !initial.starts@.contains_key(id.0) {
            current.snapshots@ == prior.snapshots@.push((id, current.snapshots@.last().1))
        } else { current.snapshots@ == prior.snapshots@ },
    ensures capture_order(m, initial, current, seen.push(id)),
{
    let keep = |x: NodeId| live_block(m, x) && !initial.starts@.contains_key(x.0);
    let ids = seen.filter(keep);
    let next = seen.push(id).filter(keep);
    let start = initial.snapshots@.len();
    seen.lemma_filter_push(id, keep);
    assert forall|i: int| 0 <= i < next.len() implies
        current.snapshots@[start + i].0 == #[trigger] next[i] by {
        if i < ids.len() { assert(prior.snapshots@[start+i].0 == ids[i]); }
        else { assert(start + i == prior.snapshots@.len()); }
    }
}

pub(super) open spec fn captured(
    m: Map<u64, Node<NodeKind>>, initial: Pending, current: Pending,
    seen: Seq<NodeId>, index: usize,
) -> bool {
    &&& capture_order(m, initial, current, seen)
    &&& forall|id: NodeId| #[trigger] current.starts@.contains_key(id.0) ==
        (initial.starts@.contains_key(id.0) || (seen.contains(id) && live_block(m, id)))
    &&& forall|k: u64| #[trigger] current.starts@.contains_key(k) ==>
        current.starts@[k] == if initial.starts@.contains_key(k) { initial.starts@[k] } else { index }
    &&& initial.snapshots@.len() <= current.snapshots@.len()
    &&& forall|i: int| 0 <= i < current.snapshots@.len() ==> {
        let entry = #[trigger] current.snapshots@[i];
        if i < initial.snapshots@.len() { entry == initial.snapshots@[i] }
        else { restored_text(m, entry.0, entry.1) }
    }
}

pub(super) open spec fn subtree_saved(
    m: Map<u64, Node<NodeKind>>, root: NodeId, initial: Pending, current: Pending, index: usize,
) -> bool {
    exists|seen: Seq<NodeId>, stacks: Seq<Seq<NodeId>>, choices: Seq<bool>| {
        &&& #[trigger] follows(m, root, seen, stacks, choices)
        &&& stacks.last().len() == 0 && seen.no_duplicates()
        &&& forall|i: int| 0 <= i < seen.len() ==> #[trigger] choices[i]
        &&& forall|x: NodeId| #[trigger] seen.contains(x) == (x == root ||
            exists|i: int| 0 <= i < seen.len() && #[trigger] choices[i]
                && crate::forest::children(m, seen[i].0).contains(x))
        &&& captured(m, initial, current, seen, index)
    }
}

pub(super) open spec fn block_root(m: Map<u64, Node<NodeKind>>, root: NodeId) -> bool {
    m.contains_key(root.0) && crate::kind::block_kind(m[root.0].kind)
}
}

impl Pending {
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires old(self).valid(), readable(*arena),
        ensures
            final(self).valid(),
            if block_root(arena.nodes@, root) {
                subtree_saved(arena.nodes@, root, *old(self), *final(self), changes.len() as usize)
            } else {
                *final(self) == *old(self)
            },
    ))]
    pub(super) fn before_removal(
        &mut self,
        arena: &Store<Node<NodeKind>>,
        root: NodeId,
        changes: &[Change],
    ) {
        if let Some(node) = arena.get(root) {
            if node.kind.is_block() {
                self.capture_subtree(arena, root, changes.len());
            }
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires old(self).valid(), readable(*arena), arena.nodes@.contains_key(root.0),
        ensures
            final(self).valid(),
            subtree_saved(arena.nodes@, root, *old(self), *final(self), index),
    ))]
    fn capture_subtree(
        &mut self,
        arena: &Store<Node<NodeKind>>,
        root: NodeId,
        index: usize,
    ) {
        let mut stack = Vec::new();
        stack.push(root);
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost m = arena.nodes@;
            let ghost d = choose|d: Map<u64, nat>| #[trigger] forest(m, d);
            let ghost mut seen = Seq::<NodeId>::empty();
            let ghost mut stacks = seq![stack@];
            let ghost mut choices = Seq::<bool>::empty();
            assert(capture_order(m, *old(self), *self, seen)) by { reveal(Seq::filter); }
        }
        #[cfg_attr(verus_keep_ghost, verus_spec(
            invariant
                self.valid(), readable(*arena), arena.nodes@ == m, forest(m, d), m.contains_key(root.0),
                follows(m, root, seen, stacks, choices), stacks.last() == stack@,
                forall|i: int| 0 <= i < seen.len() ==> #[trigger] choices[i],
                captured(m, *old(self), *self, seen, index),
            decreases m.dom().len() - seen.len(),
        ))]
        while !stack.is_empty() {
            #[cfg(verus_keep_ghost)]
            proof! { top_live(m, d, root, seen, stacks, choices); }
            let node = walk::pop_live(arena, &mut stack).expect("nonempty removal stack");
            walk::descend(&mut stack, &node.children);
            #[cfg(verus_keep_ghost)]
            proof_decl! { let ghost prior = *self; }
            if node.kind.is_text_block() {
                self.remember(node.id, index, arena);
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                let id = node.id;
                assert(stack@ == advance(m, stacks.last(), true));
                extend(m, root, seen, stacks, choices, stack@, true);
                assert(!seen.contains(id));
                assert(prior.starts@.contains_key(id.0) == old(self).starts@.contains_key(id.0));
                capture_step(m, *old(self), prior, *self, seen, id);
                assert forall|x: NodeId| #[trigger] self.starts@.contains_key(x.0) ==
                    (old(self).starts@.contains_key(x.0) || (seen.push(id).contains(x) && live_block(m, x))) by {
                    assert(prior.starts@.contains_key(x.0) ==
                        (old(self).starts@.contains_key(x.0) || (seen.contains(x) && live_block(m, x))));
                    assert(seen.push(id).contains(x) == (seen.contains(x) || x == id)) by {
                        if seen.push(id).contains(x) {
                            let j = seen.push(id).index_of(x);
                            if j < seen.len() { assert(seen[j] == x); }
                        } else if seen.contains(x) {
                            assert(seen.push(id)[seen.index_of(x)] == x);
                        } else if x == id { assert(seen.push(id)[seen.len() as int] == x); }
                    }
                }
                assert(captured(m, *old(self), *self, seen.push(id), index));
                seen = seen.push(id);
                stacks = stacks.push(stack@);
                choices = choices.push(true);
            }
        }
        #[cfg(verus_keep_ghost)]
        proof! { crate::traversal::coverage(m, d, root, seen, stacks, choices); }
    }
}

#[cfg(verus_keep_ghost)]
verus! {
impl Pending {
    pub(super) open spec fn bounded(&self, n: nat) -> bool {
        &&& self.valid()
        &&& forall|k: u64| #[trigger] self.starts@.contains_key(k) ==> self.starts@[k] <= n
    }
}
}

impl Pending {
    #[cfg_attr(verus_keep_ghost, verus_spec(
        requires
            old(self).bounded(old(changes)@.len()),
            roots_match(doc.arena.nodes@, doc.blocks@),
            (old(self).snapshots@.len() > 0 || matches!(edit, crate::Edit::RemoveNode(_)))
                ==> readable(doc.arena),
        ensures
            final(self).bounded(final(changes)@.len()),
            match edit {
                crate::Edit::RemoveNode(id) => {
                    &&& final(changes)@ == old(changes)@
                    &&& if block_root(doc.arena.nodes@, *id) {
                        subtree_saved(doc.arena.nodes@, *id, *old(self), *final(self), old(changes)@.len() as usize)
                    } else { *final(self) == *old(self) }
                },
                crate::Edit::InsertNode { .. } | crate::Edit::ReplaceNodeText { .. } =>
                    *final(self) == *old(self) && final(changes)@ == old(changes)@,
                _ => final(self).snapshots@.len() == 0
                    && finalized(*doc, *old(self), old(changes)@, final(changes)@),
            },
    ))]
    pub(crate) fn prepare(
        &mut self,
        doc: &crate::Document,
        edit: &crate::Edit,
        changes: &mut Vec<Change>,
    ) {
        match edit {
            crate::Edit::RemoveNode(id) => self.before_removal(&doc.arena, *id, changes),
            // A node write can occur halfway through a move. Resolve the saved
            // caret only after the block and its final text have been restored.
            crate::Edit::InsertNode { .. } | crate::Edit::ReplaceNodeText { .. } => {}
            _ => self.finalize(changes, doc),
        }
    }
}

#[cfg(test)]
mod tests {
    use crate::builder::{block, document, paragraph, text};
    use crate::kind;

    #[test]
    fn capture_uses_the_current_log_length_only_for_live_blocks() {
        let mut leaf = None;
        let doc = document([paragraph([text("abc").capture(&mut leaf)])]).unwrap();
        let block = doc.blocks()[0];
        let missing = doc.unissued_node_ids().next().unwrap();
        let changes = [super::Change::RemoveBlock { block: missing, into: None }];
        let mut pending = super::empty();

        pending.before_removal(&doc.arena, missing, &changes);
        pending.before_removal(&doc.arena, leaf.unwrap(), &changes);
        assert!(pending.is_empty());
        pending.before_removal(&doc.arena, block, &changes);
        assert_eq!(pending.starts[&block.0], changes.len());
        assert_eq!(pending.snapshots, vec![(block, "abc".to_owned())]);
    }

    #[test]
    fn overlapping_captures_keep_first_cutoffs_and_exclude_siblings() {
        let (mut first, mut second) = (None, None);
        let doc = document([
            block(kind::BlockQuote, [
                paragraph([text("猫")]).capture(&mut first),
                block(kind::BlockQuote, [paragraph([text("😀")]).capture(&mut second)]),
            ]),
            paragraph([text("outside")]),
        ])
        .unwrap();
        let (a, b) = (first.unwrap(), second.unwrap());
        let mut pending = super::empty();
        pending.capture_subtree(&doc.arena, b, 2);
        pending.capture_subtree(&doc.arena, doc.blocks()[0], 5);
        pending.capture_subtree(&doc.arena, doc.blocks()[0], 7);

        assert_eq!(pending.snapshots, vec![(b, "😀".to_owned()), (a, "猫".to_owned())]);
        assert_eq!(pending.starts.len(), 2);
        assert_eq!(pending.starts[&b.0], 2);
        assert_eq!(pending.starts[&a.0], 5);
    }
}
