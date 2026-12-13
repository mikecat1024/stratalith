use crate::{
    DocumentOperation, OperationId, heads::{Heads, updated, valid}, writer::Writer,
};
use vstd::prelude::*;

verus! {
pub(crate) open spec fn recorded(xs: Seq<DocumentOperation>, id: OperationId) -> bool {
    exists|i: int| 0 <= i < xs.len() && (#[trigger] xs[i]).id == id
}

pub(crate) open spec fn covers(h: &Heads, id: OperationId) -> bool {
    let key = Writer(id.writer);
    let head = h@[key];
    &&& h@.contains_key(key)
    &&& id.sequence < head.sequence
        || (id.sequence == head.sequence && id.operation <= head.operation)
}

// Every operation is bounded by its writer's head. Requiring the head
// itself to occur in the log rules out invented writers and timestamps.
pub(crate) open spec fn indexed(h: &Heads, xs: Seq<DocumentOperation>) -> bool {
    &&& valid(h)
    &&& forall|i: int| 0 <= i < xs.len() ==> covers(h, (#[trigger] xs[i]).id)
    &&& forall|k: Writer| #[trigger] h@.contains_key(k) ==> recorded(xs, h@[k])
}

pub(crate) proof fn empty(h: &Heads)
    requires valid(h), h@ == Map::empty(),
    ensures indexed(h, seq![]),
{}

pub(crate) proof fn append(a: &Heads, b: &Heads, xs: Seq<DocumentOperation>, op: DocumentOperation)
    requires indexed(a, xs), valid(b), updated(a@, b@, op.id),
    ensures indexed(b, xs.push(op)),
{
    let ys = xs.push(op);
    assert forall|i: int| 0 <= i < ys.len() implies covers(b, (#[trigger] ys[i]).id) by {
        if i < xs.len() {
            assert(ys[i] == xs[i]);
            assert(covers(a, xs[i].id));
        } else {
            assert(ys[i] == op);
        }
    }
    assert forall|k: Writer| #[trigger] b@.contains_key(k) implies recorded(ys, b@[k]) by {
        if b@[k] == op.id {
            assert(ys[xs.len() as int] == op);
        } else {
            assert(a@.contains_key(k) && b@[k] == a@[k]);
            assert(recorded(xs, a@[k]));
            let i = choose|i: int| 0 <= i < xs.len() && (#[trigger] xs[i]).id == a@[k];
            assert(ys[i] == xs[i]);
        }
    }
}

pub(crate) proof fn duplicate(a: &Heads, b: &Heads, xs: Seq<DocumentOperation>, id: OperationId)
    requires indexed(a, xs), valid(b), updated(a@, b@, id), recorded(xs, id),
    ensures b@ == a@, indexed(b, xs),
{
    let i = choose|i: int| 0 <= i < xs.len() && (#[trigger] xs[i]).id == id;
    assert(covers(a, xs[i].id));
    assert(b@ == a@);
}
}
