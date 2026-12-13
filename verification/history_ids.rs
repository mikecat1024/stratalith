use crate::{
    EditGroup, OperationId, Selection, UndoHistory,
    edit_group::{extends, recorded},
};
use vstd::prelude::*;

verus! {
type History = UndoHistory<EditGroup>;

pub(crate) open spec fn present(groups: Seq<EditGroup>, g: int, i: int) -> bool {
    0 <= g < groups.len() && 0 <= i < groups[g].operations@.len()
}

// Undo moves the boundary without deleting the redo branch. The order
// therefore covers every retained operation on both sides of that boundary.
pub(crate) open spec fn ordered(h: History, time: u64) -> bool {
    let xs = h.entries();
    &&& forall|g: int, i: int| present(xs, g, i) ==> {
        let id = #[trigger] xs[g].operations@[i];
        &&& id.operation == 0
        &&& 0 < id.sequence <= time
    }
    &&& forall|g: int, i: int, k: int, j: int|
        present(xs, g, i) && present(xs, k, j) && (g < k || (g == k && i < j))
        ==> (#[trigger] xs[g].operations@[i]).sequence < (#[trigger] xs[k].operations@[j]).sequence
}

pub(crate) proof fn advance(
    a: History, b: History, time: u64, id: OperationId,
    dispatch: Selection, after: Selection, at: Option<u128>,
)
    requires
        a.valid(), ordered(a, time), id.sequence > time, id.operation == 0,
        recorded(a, b, id, dispatch, after, at),
    ensures ordered(b, id.sequence),
{
    let xs = a.entries();
    let ys = b.entries();
    let last = ys.len() - 1;
    let end = ys.last().operations@.len() - 1;
    // Only the final operation is new. A fresh group may replace an entire
    // redo suffix, but the coordinates of retained operations never shift.
    assert forall|g: int, i: int| present(ys, g, i) implies {
        let op = #[trigger] ys[g].operations@[i];
        if g == last && i == end { op == id }
        else { present(xs, g, i) && op == xs[g].operations@[i] }
    } by {
        if g < last {
            assert(ys[g] == ys.drop_last()[g]);
            if extends(a, dispatch, at) {
                assert(xs.drop_last()[g] == xs[g]);
            } else {
                assert(xs.take(a.boundary() as int)[g] == xs[g]);
            }
        } else if extends(a, dispatch, at) {
            assert(ys[g].operations@ == xs[g].operations@.push(id));
        } else {
            assert(ys[g].operations@ == seq![id]);
        }
    }
    assert forall|g: int, i: int| present(ys, g, i) implies {
        let op = #[trigger] ys[g].operations@[i];
        &&& op.operation == 0
        &&& 0 < op.sequence <= id.sequence
    } by {
        if g != last || i != end { assert(ys[g].operations@[i] == xs[g].operations@[i]); }
    }
    assert forall|g: int, i: int, k: int, j: int|
        present(ys, g, i) && present(ys, k, j) && (g < k || (g == k && i < j))
        implies (#[trigger] ys[g].operations@[i]).sequence < (#[trigger] ys[k].operations@[j]).sequence by {
        assert(g != last || i != end);
        assert(ys[g].operations@[i] == xs[g].operations@[i]);
        if k != last || j != end { assert(ys[k].operations@[j] == xs[k].operations@[j]); }
    }
}

pub(crate) proof fn unchanged(a: History, b: History, time: u64, next: u64)
    requires ordered(a, time), a.entries() == b.entries(), time <= next,
    ensures ordered(b, next),
{}
}
