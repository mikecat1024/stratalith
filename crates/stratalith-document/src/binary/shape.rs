use crate::{Document, DocumentError, NodeKind};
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
use crate::{NodeId, forest::forest, order::{order, insert}, placement::placement,
    placement_invariant::retained, wrap::sound};

#[cfg(verus_keep_ghost)]
verus! {
pub(super) type State<B> = (B, Document, Seq<Slot<NodeId>>);

// Only the specification materializes all unfilled child positions. Each
// step must preserve every existing kind and parent and insert in order.
#[verifier::prophetic]
pub(super) open spec fn step<B, F: Fn(B) -> Option<(B, NodeKind, u32)>>(
    record: F, before: State<B>, after: State<B>, item: (NodeKind, u32),
) -> bool {
    let (input, a, todo) = before;
    let (rest, b, pending) = after;
    let (kind, count) = item;
    let (parent, index) = todo[0];
    let id = NodeId(a.arena.next_id);
    let m = a.arena.nodes@;
    let n = b.arena.nodes@;
    &&& todo.len() > 0
    &&& record.ensures((input,), Some((rest, kind, count)))
    &&& sound(b) && b.arena.next_id == a.arena.next_id + 1
    &&& !m.contains_key(id.0) && n.dom() == m.dom().insert(id.0)
    &&& retained(m, n) && n[id.0].parent == parent && n[id.0].kind == kind
    &&& n[id.0].children@.len() == 0
    &&& order(b) == insert(order(a), parent, index as int, id)
    &&& pending == children(Some(id), count) + todo.skip(1)
}

#[verifier::prophetic]
pub(super) open spec fn prefix<B, F: Fn(B) -> Option<(B, NodeKind, u32)>>(
    initial: B, roots: u32, record: F, steps: Seq<State<B>>, items: Seq<(NodeKind, u32)>,
) -> bool {
    let first = steps[0];
    &&& steps.len() == items.len() + 1
    &&& first.0 == initial && first.2 == children(None, roots)
    &&& sound(first.1) && first.1.arena.next_id == 0 && first.1.blocks@.len() == 0
    &&& first.1.arena.nodes@ == Map::empty()
    &&& forall|i: int| 0 <= i < items.len() ==>
        step(record, steps[i], steps[i+1], #[trigger] items[i])
}

#[verifier::prophetic]
pub(super) open spec fn outcome<B, F: Fn(B) -> Option<(B, NodeKind, u32)>>(
    initial: B, roots: u32, budget: u32, record: F,
    steps: Seq<State<B>>, items: Seq<(NodeKind, u32)>,
    result: Result<Option<(B, Document)>, DocumentError>,
) -> bool {
    let (input, doc, todo) = steps.last();
    &&& prefix(initial, roots, record, steps, items)
    &&& items.len() <= budget
    &&& sound(doc) && doc.arena.next_id == items.len()
    &&& match result {
        Ok(Some(pair)) => todo.len() == 0 && pair == (input, doc),
        Ok(None) => todo.len() > 0 && (items.len() == budget || record.ensures((input,), None)),
        Err(e) => todo.len() > 0 && items.len() < budget && exists|item: (B, NodeKind, u32)|
            #[trigger] record.ensures((input,), Some(item)) &&
            forall|d: Map<u64, nat>| #[trigger] forest(doc.arena.nodes@, d) ==>
                placement(doc, d, todo[0].0, todo[0].1, item.1) == Err(e),
    }
}
}

// Each successful iteration consumes one record from the input budget,
// even if its child count is larger than the remaining input.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires forall|input: B| #[trigger] record.requires((input,)),
    ensures
        r matches Ok(Some((_, doc))) ==> sound(doc) && doc.arena.next_id <= budget,
        exists|steps: Seq<State<B>>, items: Seq<(NodeKind, u32)>|
            #[trigger] outcome(initial, roots, budget, record, steps, items, r),
))]
pub(super) fn read<B, F: Fn(B) -> Option<(B, NodeKind, u32)>>(
    initial: B,
    roots: u32,
    budget: u32,
    record: F,
) -> Result<Option<(B, Document)>, DocumentError> {
    let mut stack = Vec::new();
    push(&mut stack, None, roots);
    let mut doc = super::empty();
    let mut input = initial;
    let mut left = budget;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost mut steps: Seq<State<B>> = seq![(initial, doc, children(None, roots))];
        let ghost mut items: Seq<(NodeKind, u32)> = seq![];
    }
    #[cfg(verus_keep_ghost)]
    proof! { assert(pending(stack@) =~= children(None, roots)); }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            valid(stack@), sound(doc), doc.arena.next_id == items.len(),
            items.len() + left == budget,
            steps.last() == (input, doc, pending(stack@)),
            prefix(initial, roots, record, steps, items),
            forall|b: B| #[trigger] record.requires((b,)),
        decreases left,
    ))]
    loop {
        let Some((parent, index)) = take(&mut stack) else {
            #[cfg(verus_keep_ghost)]
            proof! { assert(outcome(initial, roots, budget, record, steps, items, Ok(Some((input, doc))))); }
            return Ok(Some((input, doc)));
        };
        if left == 0 {
            #[cfg(verus_keep_ghost)]
            proof! { assert(outcome(initial, roots, budget, record, steps, items, Ok(None))); }
            return Ok(None);
        }
        let Some((next, kind, count)) = record(input) else {
            #[cfg(verus_keep_ghost)]
            proof! { assert(outcome(initial, roots, budget, record, steps, items, Ok(None))); }
            return Ok(None);
        };
        let id = match doc.insert_fresh(parent, index, kind) {
            Ok(id) => id,
            Err(e) => {
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(record.ensures((input,), Some((next, kind, count))));
                    assert forall|d: Map<u64, nat>| #[trigger] forest(doc.arena.nodes@, d) implies
                        placement(doc, d, parent, index, kind) == Err(e) by {}
                    assert(outcome(initial, roots, budget, record, steps, items, Err(e)));
                }
                return Err(e);
            }
        };
        input = next;
        push(&mut stack, Some(id), count);
        left -= 1;
        #[cfg(verus_keep_ghost)]
        proof! {
            let path = steps.push((input, doc, pending(stack@)));
            let records = items.push((kind, count));
            assert(step(record, steps.last(), path.last(), (kind, count)));
            assert forall|i: int| 0 <= i < records.len() implies
                step(record, path[i], path[i+1], #[trigger] records[i]) by {
                if i < items.len() {
                    assert(step(record, steps[i], steps[i+1], items[i]));
                }
            }
            steps = path;
            items = records;
        }
    }
}
