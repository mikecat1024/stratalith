use crate::element::ElementId;
use crate::registration::{complete, fresh, piece, prefix};
use crate::run::Run;
use crate::run_map::{Runs, layout};
use crate::sibling::{Sibling, earlier};
use vstd::prelude::*;

verus! {
pub(crate) open spec fn ids(m: Runs, roots: Seq<ElementId>, parent: Option<ElementId>) -> Seq<ElementId> {
    match parent {
        None => roots,
        Some(k) => m[k].children@,
    }
}

pub(crate) open spec fn live(m: Runs, parent: Option<ElementId>) -> bool {
    parent.is_none() || m.contains_key(parent.unwrap())
}

pub(crate) open spec fn position(m: Runs, list: Seq<ElementId>, new: Sibling, pos: usize) -> bool {
    &&& pos <= list.len()
    &&& forall|i: int| 0 <= i < list.len() ==>
        (i < pos) == earlier((#[trigger] list[i], m[list[i]].timestamp), new)
}

pub(crate) open spec fn attached(
    a: Runs, roots: Seq<ElementId>, b: Runs, out: Seq<ElementId>,
    parent: Option<ElementId>, first: ElementId, time: u64, text: Seq<char>, pos: usize,
) -> bool {
    &&& layout(a) && layout(b) && live(a, parent) && fresh(a, first.insertion)
    &&& first.character == 0 && text.len() > 0
    &&& position(a, ids(a, roots, parent), (first, time), pos)
    &&& complete(b, first.insertion, text)
    &&& forall|k: ElementId| #[trigger] a.contains_key(k) ==> {
        &&& b.contains_key(k)
        &&& b[k].timestamp == a[k].timestamp
        &&& b[k] == (Run { children: b[k].children, ..a[k] })
    }
    &&& forall|p: Option<ElementId>| live(a, p) ==> #[trigger] ids(b, out, p) ==
        if p == parent { ids(a, roots, p).insert(pos as int, first) } else { ids(a, roots, p) }
    &&& forall|k: ElementId| #[trigger] b.contains_key(k) ==>
        if k.insertion == first.insertion { piece(k, b[k], text, time) } else { a.contains_key(k) }
}
}

verus! {
// Between linking and registration the first key is still pending.
// Changing the incoming link must leave every stored scalar in place.
pub(crate) open spec fn pending(
    a: Runs, roots: Seq<ElementId>, m: Runs, out: Seq<ElementId>,
    parent: Option<ElementId>, first: ElementId, pos: usize,
) -> bool {
    &&& m.dom() == a.dom()
    &&& forall|k: ElementId| #[trigger] a.contains_key(k) ==>
        m[k] == (Run { children: m[k].children, ..a[k] })
    &&& forall|p: Option<ElementId>| live(a, p) ==> #[trigger] ids(m, out, p) ==
        if p == parent { ids(a, roots, p).insert(pos as int, first) } else { ids(a, roots, p) }
}

pub(crate) proof fn prepare(
    a: Runs, roots: Seq<ElementId>, m: Runs, out: Seq<ElementId>,
    parent: Option<ElementId>, first: ElementId, pos: usize,
)
    requires layout(a), fresh(a, first.insertion), pending(a, roots, m, out, parent, first, pos),
    ensures layout(m), fresh(m, first.insertion),
{
    assert forall|k: ElementId| #[trigger] m.contains_key(k) implies crate::run::valid(k, m[k]) by {
        assert(a.contains_key(k));
    }
    assert forall|x: ElementId, y: ElementId|
        #[trigger] m.contains_key(x) && #[trigger] m.contains_key(y) && x != y
        implies crate::run_map::apart(x, m[x].len, y, m[y].len) by {
        assert(a.contains_key(x) && a.contains_key(y));
    }
}

pub(crate) proof fn finish(
    a: Runs, roots: Seq<ElementId>, m: Runs, b: Runs, out: Seq<ElementId>,
    parent: Option<ElementId>, first: ElementId, time: u64, text: Seq<char>, pos: usize,
)
    requires
        layout(a), fresh(a, first.insertion), first.character == 0, text.len() > 0,
        live(a, parent), position(a, ids(a, roots, parent), (first, time), pos),
        pending(a, roots, m, out, parent, first, pos),
        prefix(m, b, first.insertion, text, time, text.len() as int),
        complete(b, first.insertion, text),
    ensures attached(a, roots, b, out, parent, first, time, text, pos),
{
    assert forall|p: Option<ElementId>| live(a, p) implies #[trigger] ids(b, out, p) ==
        if p == parent { ids(a, roots, p).insert(pos as int, first) } else { ids(a, roots, p) } by {
        if let Some(k) = p { assert(m.contains_key(k)); }
        assert(ids(b, out, p) == ids(m, out, p));
    }
}
}

use crate::attachment_order::ordered;
use crate::attachment_parent::{placed, edge};
use crate::attachment_rank::acyclic;
use crate::element::OperationId;
use crate::registration::covered;
use crate::run_map::{divided, owner, predecessor};

verus! {
pub(crate) open spec fn forest(m: Runs, roots: Seq<ElementId>) -> bool {
    layout(m) && ordered(m, roots) && placed(m, roots) && acyclic(m)
}

// The range iterator supplies the greatest key at or below the query,
// together with the scalar length read from that same entry.
pub(crate) open spec fn candidate(m: Runs, anchor: ElementId, entry: Option<(ElementId, usize)>) -> bool {
    match entry {
        None => predecessor(m, anchor, None),
        Some((k, len)) => predecessor(m, anchor, Some(k)) && len == m[k].len,
    }
}

pub(crate) proof fn locate(m: Runs, anchor: ElementId, entry: Option<(ElementId, usize)>)
    requires layout(m), covered(m, anchor), candidate(m, anchor, entry),
    ensures entry.is_some(), owner(m, entry.unwrap().0, anchor), entry.unwrap().1 == m[entry.unwrap().0].len,
{
    let k = choose|k: ElementId| #[trigger] owner(m, k, anchor);
    let found = match entry { None => None, Some((key, _)) => Some(key) };
    crate::run_map::resolve(m, anchor, found, k);
}

pub(crate) proof fn split(
    a: Runs, b: Runs, roots: Seq<ElementId>, key: ElementId, cut: ElementId,
)
    requires forest(a, roots), divided(a, b, key, cut),
    ensures forest(b, roots), crate::attachment_values::preserves(a, b),
{
    crate::attachment_order::split(a, b, roots, key, cut);
    crate::attachment_parent::split(a, b, roots, key, cut);
    crate::attachment_rank::split(a, b, roots, key, cut);
    crate::attachment_values::split(a, b, key, cut);
}

pub(crate) open spec fn site(m: Runs, anchor: Option<ElementId>, parent: Option<ElementId>) -> bool {
    match anchor {
        None => parent.is_none(),
        Some(id) => parent.is_some() && owner(m, parent.unwrap(), id)
            && parent.unwrap().character + m[parent.unwrap()].len == id.character + 1,
    }
}

pub(crate) proof fn effect(
    a: Runs, roots: Seq<ElementId>, b: Runs, out: Seq<ElementId>,
    anchor: Option<ElementId>, parent: Option<ElementId>, first: ElementId, time: u64, text: Seq<char>,
)
    requires site(a, anchor, parent),
        exists|pos: usize| #[trigger] attached(a, roots, b, out, parent, first, time, text, pos),
    ensures site(b, anchor, parent), edge(b, out, parent, first), complete(b, first.insertion, text),
        crate::attachment_values::preserves(a, b),
        forall|k: ElementId| #[trigger] b.contains_key(k) && k.insertion == first.insertion
            ==> b[k].timestamp == time && b[k].deletions@.is_empty(),
        forall|id: ElementId| #[trigger] covered(b, id) == (covered(a, id)
            || (id.insertion == first.insertion && id.character < text.len())),
        forall|op: OperationId| #[trigger] fresh(b, op) == (fresh(a, op) && op != first.insertion),
{
    let pos = choose|pos: usize| #[trigger] attached(a, roots, b, out, parent, first, time, text, pos);
    crate::attachment_values::attach(a, roots, b, out, parent, first, time, text, pos);
    assert(ids(b, out, parent)[pos as int] == first);
    assert forall|id: ElementId| #[trigger] covered(b, id) == (covered(a, id)
        || (id.insertion == first.insertion && id.character < text.len())) by {
        if covered(a, id) {
            let k = choose|k: ElementId| #[trigger] owner(a, k, id);
            assert(owner(b, k, id));
        }
        if id.insertion != first.insertion && covered(b, id) {
            let k = choose|k: ElementId| #[trigger] owner(b, k, id);
            assert(a.contains_key(k));
            assert(owner(a, k, id));
        }
    }
    assert(b.contains_key(first));
    assert forall|op: OperationId| #[trigger] fresh(b, op) == (fresh(a, op) && op != first.insertion) by {
        if fresh(b, op) {
            assert forall|k: ElementId| #[trigger] a.contains_key(k) implies k.insertion != op by {
                assert(b.contains_key(k));
            }
        }
    }
}
}
