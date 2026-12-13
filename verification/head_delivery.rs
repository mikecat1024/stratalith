use crate::{
    ApplyOutcome, DocumentOperation, OperationId, document_log, document_trace::{Reply, State, step},
    head_log::{self, indexed, recorded}, heads::{self, Heads, updated}, writer::{self, Writer},
};
use vstd::{prelude::*, std_specs::cmp::OrdSpec};

verus! {
pub(crate) fn observe(
    h: &mut Heads, op: &DocumentOperation, reply: &Reply, Ghost(a): Ghost<State>, Ghost(b): Ghost<State>,
)
    requires
        indexed(old(h), a.0.entries()), document_log::indexed(&a.0), step(a, b, *op, *reply),
    ensures
        indexed(final(h), b.0.entries()),
        reply.is_err() ==> *final(h) == *old(h),
        *reply != Ok(ApplyOutcome::Applied) ==> final(h)@ == old(h)@,
        reply.is_ok() ==> updated(old(h)@, final(h)@, op.id),
{
    if reply.is_ok() {
        heads::record(h, op.id);
        proof {
            if *reply == Ok(ApplyOutcome::Applied) {
                let last = b.0.entries().last();
                assert(last.id == op.id);
                assert(b.0.entries() == a.0.entries().push(last));
                head_log::append(old(h), h, a.0.entries(), last);
            } else {
                assert(a.0.index().contains_key(op.id));
                let i = a.0.index()[op.id] as int;
                assert(0 <= i < a.0.entries().len() && a.0.entries()[i].id == op.id);
                assert(recorded(a.0.entries(), op.id));
                head_log::duplicate(old(h), h, a.0.entries(), op.id);
            }
        }
    }
}

pub(crate) open spec fn dominates(head: OperationId, id: OperationId) -> bool {
    head.writer == id.writer && (head.sequence > id.sequence
        || (head.sequence == id.sequence && head.operation >= id.operation))
}

// Express the result directly in terms of log entries, independent of
// the intermediate map and of the order in which writers were observed.
pub(crate) open spec fn exact(xs: Seq<DocumentOperation>, deps: Seq<OperationId>) -> bool {
    &&& forall|j: int| 0 <= j < deps.len() ==> recorded(xs, #[trigger] deps[j])
    &&& forall|j: int, k: int| 0 <= j < k < deps.len() ==>
        (#[trigger] deps[j]).writer != (#[trigger] deps[k]).writer
    &&& forall|i: int| 0 <= i < xs.len() ==> {
        let id = (#[trigger] xs[i]).id;
        exists|j: int| 0 <= j < deps.len() && dominates(#[trigger] deps[j], id)
    }
}

pub(crate) fn dependencies(h: &Heads, Ghost(xs): Ghost<Seq<DocumentOperation>>) -> (out: Vec<OperationId>)
    requires indexed(h, xs),
    ensures heads::dependency_list(h, out@), exact(xs, out@),
{
    let out = heads::dependencies(h);
    proof {
        let deps = out@;
        assert forall|j: int| 0 <= j < deps.len() implies recorded(xs, #[trigger] deps[j]) by {
            assert(h@.contains_key(Writer(deps[j].writer)));
        }
        writer::order_laws();
        assert forall|j: int, k: int| 0 <= j < k < deps.len() implies
            (#[trigger] deps[j]).writer != (#[trigger] deps[k]).writer by {
            let a = Writer(deps[j].writer);
            let b = Writer(deps[k].writer);
            assert(a.cmp_spec(&b) is Less);
            crate::operation_order::pair(writer::key(a.0), writer::key(b.0));
        }
        assert forall|i: int| 0 <= i < xs.len() implies {
            let id = (#[trigger] xs[i]).id;
            exists|j: int| 0 <= j < deps.len() && dominates(#[trigger] deps[j], id)
        } by {
            let id = xs[i].id;
            let key = Writer(id.writer);
            assert(head_log::covers(h, id));
            assert(h@.contains_key(key));
            assert(deps.contains(h@[key]));
            let j = deps.index_of(h@[key]);
            assert(deps[j] == h@[key]);
            assert(dominates(deps[j], id));
        }
    }
    out
}
}
