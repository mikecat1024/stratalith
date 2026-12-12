use crate::{Document, DocumentError, NodeId, NodeKind, order::order,
    snapshot_shape::{self as shape, State, Items, step, prefix, outcome},
    restore_model::{Plan, entry, aligned, describes, kind_at, count_at},
    payload::{record, complete}, field::word, layout,
    payload_injective::{unique, number, same}, forest::forest, placement::placement,
    restore_equiv::{self, equivalent, renamed}, restore_advance, restore_placement, wrap::sound};
use vstd::prelude::*;

verus! {
proof fn word_prefix(a: u32, b: u32, x: Seq<u8>, y: Seq<u8>)
    requires word(a) + x == word(b) + y,
    ensures a == b, x == y,
{
    assert((word(a) + x).take(4) =~= word(a));
    assert((word(b) + y).take(4) =~= word(b));
    number(a, b);
    assert((word(a) + x).skip(4) =~= x);
    assert((word(b) + y).skip(4) =~= y);
}

proof fn record_prefix(
    a: NodeKind, n: u32, x: Seq<u8>, b: NodeKind, m: u32, y: Seq<u8>,
)
    requires layout::fits(a), layout::fits(b), record(a, n, x) == record(b, m, y),
    ensures same(a, b), n == m, x == y,
{
    hide(crate::reader::encoded);
    hide(crate::reader::fits);
    assert(record(a, n, x) =~= layout::bytes(a) + (word(n) + x));
    assert(record(b, m, y) =~= layout::bytes(b) + (word(m) + y));
    unique(a, word(n) + x, b, word(m) + y);
    word_prefix(n, m, x, y);
}

spec fn matches_prefix(src: Document, plan: Plan, state: State, i: int) -> bool {
    &&& aligned(src, plan.ids, state.1, i)
    &&& state.0 == plan.body[i]
    &&& state.2 == plan.todo[i]
    &&& order(state.1) == plan.orders[i]
}

proof fn advance(
    src: Document, plan: Plan, raw: Seq<u8>, i: int,
    a: State, b: State, item: (NodeKind, u32),
)
    requires describes(src, plan, raw), matches_prefix(src, plan, a, i), step(a, b, item),
    ensures i < plan.ids.len(), matches_prefix(src, plan, b, i + 1),
{
    if i == plan.ids.len() {
        assert(plan.todo[i].len() == 0);
        assert(false);
    }
    assert(entry(src, plan, i));
    record_prefix(kind_at(src, plan, i), count_at(src, plan, i), plan.body[i+1], item.0, item.1, b.0);
    restore_advance::advance(src, plan.ids, i, a, b, item);
    assert(order(b.1) == plan.orders[i+1]);
}

proof fn induction(
    src: Document, plan: Plan, raw: Seq<u8>, roots: u32, steps: Seq<State>, items: Items, i: int,
)
    requires describes(src, plan, raw), prefix(raw, roots, steps, items), 0 <= i <= items.len(),
    ensures matches_prefix(src, plan, steps[i], i),
    decreases i,
{
    if i == 0 {
        word_prefix(src.blocks@.len() as u32, roots, plan.body[0], steps[0].0);
        restore_advance::base(src, plan.ids, steps[0].1);
    } else {
        induction(src, plan, raw, roots, steps, items, i-1);
        assert(step(steps[i-1], steps[i], items[i-1]));
        advance(src, plan, raw, i-1, steps[i-1], steps[i], items[i-1]);
    }
}

proof fn can_place(
    src: Document, plan: Plan, raw: Seq<u8>, state: State, i: int,
    k: NodeKind, n: u32, rest: Seq<u8>, d: Map<u64, nat>,
)
    requires describes(src, plan, raw), matches_prefix(src, plan, state, i),
        i < plan.ids.len(), layout::fits(k), state.0 == record(k, n, rest),
        forest(state.1.arena.nodes@, d),
    ensures placement(state.1, d, state.2[0].0, state.2[0].1, k) == Ok(()),
{
    assert(entry(src, plan, i));
    record_prefix(kind_at(src, plan, i), count_at(src, plan, i), plan.body[i+1], k, n, rest);
    restore_placement::legal(src, plan.ids, state.1, i, state.2[0].0, state.2[0].1, k, d);
}

proof fn finish(
    src: Document, plan: Plan, raw: Seq<u8>, roots: u32, steps: Seq<State>, items: Items,
    r: Result<Option<Document>, DocumentError>,
)
    requires describes(src, plan, raw), renamed(src, plan.ids, plan.orders.last()),
        outcome(raw, roots, steps, items, r),
    ensures r.is_ok(), r.unwrap().is_some(), equivalent(src, r.unwrap().unwrap()),
        aligned(src, plan.ids, r.unwrap().unwrap(), plan.ids.len() as int),
        order(r.unwrap().unwrap()) == plan.orders.last(),
{
    let i = items.len() as int;
    induction(src, plan, raw, roots, steps, items, i);
    let (input, doc, slots) = steps.last();
    if i < plan.ids.len() {
        assert(entry(src, plan, i));
        assert(slots.len() > 0 && i < u32::MAX);
        assert(input == record(kind_at(src, plan, i), count_at(src, plan, i), plan.body[i+1]));
        assert(complete(input));
        if let Err(e) = r {
            let (k, n, rest) = choose|k: NodeKind, n: u32, rest: Seq<u8>|
                layout::fits(k) && input == #[trigger] record(k, n, rest) &&
                forall|d: Map<u64, nat>| #[trigger] forest(doc.arena.nodes@, d) ==>
                    placement(doc, d, slots[0].0, slots[0].1, k) == Err(e);
            let d = choose|d: Map<u64, nat>| #[trigger] forest(doc.arena.nodes@, d);
            can_place(src, plan, raw, steps.last(), i, k, n, rest, d);
            assert(false);
        }
        assert(false);
    }
    assert(i == plan.ids.len());
    assert(slots.len() == 0 && input.len() == 0);
    assert(r == Ok(Some(doc)));
    assert(plan.orders.last() == order(doc));
    restore_equiv::finish(src, plan.ids, doc);
}

// The premises concern source order, fields and encoded bytes only.
// Successful parsing follows from those premises.
fn restore(src: Ghost<Document>, plan: Ghost<Plan>, raw: &[u8]) -> (doc: Document)
    requires describes(src@, plan@, raw@),
    ensures equivalent(src@, doc), aligned(src@, plan@.ids, doc, plan@.ids.len() as int),
        order(doc) == plan@.orders.last(),
{
    let r = shape::read(raw);
    proof {
        crate::restore_order::finish(src@, plan@, raw@);
        assert(raw.len() >= 4);
        let (roots, steps, items) = choose|roots: u32, steps: Seq<State>, items: Items|
            #[trigger] outcome(raw@, roots, steps, items, r);
        finish(src@, plan@, raw@, roots, steps, items, r);
    }
    r.unwrap().unwrap()
}
}

verus! {
// The caller supplies the document and arbitrary header, never a plan or
// reference encoding. Only reserving the output buffer remains fallible
// for a tree whose node counts and fields fit the format.
fn roundtrip(src: &Document, header: &[u8]) -> (r: Result<Document, &'static str>)
    requires crate::restore_model::storable(*src),
    ensures r.is_ok() ==> equivalent(*src, r.unwrap()),
        r matches Err(e) ==> crate::field::capacity_error(e),
{
    proof { crate::restore_route::exists_plan(*src); }
    let ghost (plan, raw) = choose|plan: Plan, raw: Seq<u8>| #[trigger] describes(*src, plan, raw);
    let bytes = crate::persist::write(src, header)?;
    assert(bytes@ == header@ + raw);
    let (saved, body) = bytes.as_slice().split_at(header.len());
    assert(saved@ =~= header@);
    assert(body@ =~= raw);
    Ok(restore(Ghost(*src), Ghost(plan), body))
}
}

use crate::snapshot_header::{self as header, Endpoint};

verus! {
pub(crate) fn draft(
    src: &Document, anchor: Endpoint, focus: Endpoint,
    plan: Ghost<Plan>, raw: Ghost<Seq<u8>>,
) -> (r: Result<(Endpoint, Endpoint, Document), &'static str>)
    requires crate::restore_model::storable(*src), describes(*src, plan@, raw@),
        header::fits(anchor), header::fits(focus),
    ensures
        r.is_ok() ==> r.unwrap().0 == anchor && r.unwrap().1 == focus
            && equivalent(*src, r.unwrap().2)
            && aligned(*src, plan@.ids, r.unwrap().2, plan@.ids.len() as int)
            && order(r.unwrap().2) == plan@.orders.last(),
        r matches Err(e) ==> crate::field::capacity_error(e),
{
    let header = header::encode(anchor, focus).unwrap();
    let bytes = crate::persist::write(src, &header)?;
    proof {
        assert(bytes@ == header@ + raw@);
        assert(header::layout(bytes@, anchor, focus));
    }
    let (a, f, body) = header::decode(bytes.as_slice()).unwrap();
    assert(body@ =~= raw@);
    Ok((a, f, restore(Ghost(*src), plan, body)))
}
}
