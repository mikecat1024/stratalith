use super::{Reader, payload};
use crate::{Document, DocumentError};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

// A frame represents the unfilled suffix of one sibling list. Even a forged
// count of u32::MAX occupies one frame until the next record is read.
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
struct Frame<K> {
    parent: Option<K>,
    next: u32,
    count: u32,
}

#[cfg(verus_keep_ghost)]
verus! {
pub(super) type Slot<K> = (Option<K>, usize);

pub(super) open spec fn children<K>(parent: Option<K>, count: u32) -> Seq<Slot<K>> {
    Seq::new(count as nat, |i: int| (parent, i as usize))
}

spec fn valid<K>(frames: Seq<Frame<K>>) -> bool {
    forall|i: int| 0 <= i < frames.len() ==> #[trigger] frames[i].next < frames[i].count
}

spec fn pending<K>(frames: Seq<Frame<K>>) -> Seq<Slot<K>>
    decreases frames.len(),
{
    if frames.len() == 0 { Seq::empty() } else {
        let f = frames.last();
        children(f.parent, f.count).skip(f.next as int) + pending(frames.drop_last())
    }
}
}

#[cfg_attr(verus_keep_ghost, verus_spec(
    requires valid(old(stack)@),
    ensures valid(final(stack)@),
        pending(final(stack)@) == children(parent, count) + pending(old(stack)@),
))]
fn push<K>(stack: &mut Vec<Frame<K>>, parent: Option<K>, count: u32) {
    if count > 0 {
        stack.push(Frame { parent, next: 0, count });
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(stack@.drop_last() =~= old(stack)@);
            assert(children(parent, count).skip(0) =~= children(parent, count));
        }
    } else {
        #[cfg(verus_keep_ghost)]
        proof! { assert(children(parent, count) + pending(old(stack)@) =~= pending(old(stack)@)); }
    }
}

#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires valid(old(stack)@),
    ensures valid(final(stack)@),
        r.is_some() == (pending(old(stack)@).len() > 0),
        r.is_some() ==> r.unwrap() == pending(old(stack)@)[0]
            && pending(final(stack)@) == pending(old(stack)@).skip(1),
))]
fn take<K: Copy>(stack: &mut Vec<Frame<K>>) -> Option<(Option<K>, usize)> {
    let mut f = stack.pop()?;
    #[cfg(verus_keep_ghost)]
    proof! {
        let i = old(stack)@.len() - 1;
        assert(old(stack)@[i].next < old(stack)@[i].count);
        assert(valid(stack@));
        assert(pending(old(stack)@)[0] == (f.parent, f.next as usize));
    }
    let position = (f.parent, f.next as usize);
    f.next += 1;
    if f.next < f.count {
        stack.push(f);
        #[cfg(verus_keep_ghost)]
        proof! { assert(stack@.drop_last() =~= old(stack)@.drop_last()); }
    }
    #[cfg(verus_keep_ghost)]
    proof! { assert(pending(stack@) =~= pending(old(stack)@).skip(1)); }
    Some(position)
}

#[cfg(verus_keep_ghost)]
use crate::{NodeKind, NodeId, layout, field::word, forest::forest, order::{order, insert}, placement::placement,
    placement_invariant::retained, wrap::sound};

#[cfg(verus_keep_ghost)]
verus! {
pub(super) type State = (Seq<u8>, Document, Seq<Slot<NodeId>>);
pub(super) type Items = Seq<(NodeKind, u32)>;

// Only the specification materializes all unfilled child positions. Each
// record places a fresh node and preserves every existing kind and parent.
pub(super) open spec fn step(before: State, after: State, item: (NodeKind, u32)) -> bool {
    let (input, a, todo) = before;
    let (rest, b, pending) = after;
    let (kind, count) = item;
    let (parent, index) = todo[0];
    let id = NodeId(a.arena.next_id);
    let m = a.arena.nodes@;
    let n = b.arena.nodes@;
    &&& todo.len() > 0
    &&& layout::fits(kind) && input == payload::record(kind, count, rest)
    &&& sound(b) && b.arena.next_id == a.arena.next_id + 1
    &&& !m.contains_key(id.0) && n.dom() == m.dom().insert(id.0)
    &&& retained(m, n) && n[id.0].parent == parent && n[id.0].kind == kind
    &&& n[id.0].children@.len() == 0
    &&& order(b) == insert(order(a), parent, index as int, id)
    &&& pending == children(Some(id), count) + todo.skip(1)
}

pub(super) open spec fn prefix(
    raw: Seq<u8>, roots: u32, steps: Seq<State>, items: Items,
) -> bool {
    let first = steps[0];
    &&& steps.len() == items.len() + 1
    &&& raw == word(roots) + first.0 && first.2 == children(None, roots)
    &&& sound(first.1) && first.1.arena.next_id == 0 && first.1.blocks@.len() == 0
    &&& first.1.arena.nodes@ == Map::empty()
    &&& forall|i: int| 0 <= i < items.len() ==> step(steps[i], steps[i+1], #[trigger] items[i])
}

pub(super) open spec fn outcome(
    raw: Seq<u8>, roots: u32, steps: Seq<State>, items: Items,
    result: Result<Option<Document>, DocumentError>,
) -> bool {
    let (input, doc, todo) = steps.last();
    &&& prefix(raw, roots, steps, items)
    &&& 4 + 5 * items.len() + input.len() <= raw.len()
    &&& items.len() <= u32::MAX
    &&& sound(doc) && doc.arena.next_id == items.len()
    &&& match result {
        Ok(Some(tree)) => todo.len() == 0 && input.len() == 0 && tree == doc,
        Ok(None) => if todo.len() == 0 { input.len() > 0 }
            else { items.len() == u32::MAX || !payload::complete(input) },
        Err(e) => todo.len() > 0 && items.len() < u32::MAX
            && exists|k: NodeKind, count: u32, rest: Seq<u8>|
                layout::fits(k) && input == #[trigger] payload::record(k, count, rest)
                && forall|d: Map<u64, nat>| #[trigger] forest(doc.arena.nodes@, d) ==>
                    placement(doc, d, todo[0].0, todo[0].1, k) == Err(e),
    }
}
}

// Each iteration consumes a tag and a child count at minimum. Declarations
// in the input never determine the amount of memory reserved for the stack.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    ensures
        r matches Ok(Some(doc)) ==> sound(doc) && doc.arena.next_id <= u32::MAX
            && 4 + 5 * doc.arena.next_id <= raw.len(),
        if raw.len() < 4 { r == Ok(None) } else {
            exists|roots: u32, steps: Seq<State>, items: Items|
                #[trigger] outcome(raw@, roots, steps, items, r)
        },
))]
pub(super) fn read(raw: &[u8]) -> Result<Option<Document>, DocumentError> {
    let mut input = Reader::new(raw);
    let Some(roots) = input.read_u32_le() else { return Ok(None) };
    let mut stack = Vec::new();
    push(&mut stack, None, roots);
    let mut doc = super::empty();
    // The editor seeds its replica with one-based u32 node ordinals.
    let mut available = u32::MAX;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost mut steps: Seq<State> = seq![(input.bytes(), doc, children(None, roots))];
        let ghost mut items: Items = seq![];
    }
    #[cfg(verus_keep_ghost)]
    proof! { assert(pending(stack@) =~= children(None, roots)); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            raw.len() >= 4, valid(stack@), sound(doc), doc.arena.next_id == items.len(),
            items.len() + available == u32::MAX,
            4 + 5 * items.len() + input.bytes().len() <= raw.len(),
            steps.last() == (input.bytes(), doc, pending(stack@)),
            prefix(raw@, roots, steps, items),
        decreases input.bytes().len(),
    ))]
    loop {
        let Some((parent, index)) = take(&mut stack) else {
            if input.remaining() != 0 {
                #[cfg(verus_keep_ghost)]
                proof! { assert(outcome(raw@, roots, steps, items, Ok(None))); }
                return Ok(None);
            }
            #[cfg(verus_keep_ghost)]
            proof! { assert(outcome(raw@, roots, steps, items, Ok(Some(doc)))); }
            return Ok(Some(doc));
        };
        if available == 0 {
            #[cfg(verus_keep_ghost)]
            proof! { assert(outcome(raw@, roots, steps, items, Ok(None))); }
            return Ok(None);
        }
        let Some((next, kind, count)) = payload::read_node(input) else {
            #[cfg(verus_keep_ghost)]
            proof! { assert(outcome(raw@, roots, steps, items, Ok(None))); }
            return Ok(None);
        };
        let id = match doc.insert_fresh(parent, index, kind) {
            Ok(id) => id,
            Err(e) => {
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(input.bytes() == payload::record(kind, count, next.bytes()));
                    assert forall|d: Map<u64, nat>| #[trigger] forest(doc.arena.nodes@, d) implies
                        placement(doc, d, parent, index, kind) == Err(e) by {}
                    assert(outcome(raw@, roots, steps, items, Err(e)));
                }
                return Err(e);
            }
        };
        input = next;
        push(&mut stack, Some(id), count);
        available -= 1;
        #[cfg(verus_keep_ghost)]
        proof! {
            let path = steps.push((input.bytes(), doc, pending(stack@)));
            let records = items.push((kind, count));
            assert(step(steps.last(), path.last(), (kind, count)));
            assert forall|i: int| 0 <= i < records.len() implies
                step(path[i], path[i+1], #[trigger] records[i]) by {
                if i < items.len() {
                    assert(step(steps[i], steps[i+1], items[i]));
                }
            }
            steps = path;
            items = records;
        }
    }
}
