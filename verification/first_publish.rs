use crate::{DocumentOperation, ElementId, OperationId};
use crate::document_effects::ready;
use crate::document_flags::aligned;
use crate::document_local::linked;
use crate::document_log::Log;
use crate::document_render::origins;
use crate::selective::Effects;
use crate::targets::changes;
use crate::{document_winners, first_cycle, first_patch, patch_text};
use vstd::{prelude::*, std_specs::btree::btree_map_wf};

verus! {
pub(crate) open spec fn empty(log: &Log, s: &Effects) -> bool {
    &&& ready(log, s) && aligned(log, s)
    &&& log.entries().len() == 0 && log.index() == Map::empty()
    &&& s.texts@ == Map::empty()
    &&& forall|k: OperationId| #[trigger] s.undone.latest(k) == None
}

pub(crate) proof fn committed(
    log: &Log, s: &Effects, next: &Log, n: &Effects,
    op: DocumentOperation, node: OperationId, body: Seq<char>,
)
    requires
        empty(log, s), first_patch::initial(op, node, body),
        log.appended(next, op.id, &op), next.valid(), btree_map_wf(&n.texts),
        s.undone == n.undone, patch_text::filled(n.texts@, op.id, node, body),
    ensures
        first_cycle::seeded((*next, *n), op.id, node, body),
        linked((*next, *n), seq![op.id], op.id.sequence), origins((*next, *n)),
        changes(next, op.id, node), !n.undone.inactive(op.id),
        next.entries().len() == 1, next.entries()[0].id == op.id,
{
    first_patch::committed(log, next, op, node, body);
    document_winners::patch(log, next, &n.undone);
    assert(next.entries()[0] == next.entries().last());
    assert(next.index() == Map::empty().insert(op.id, 0usize));
    assert(n.texts@.contains_key(node));
    assert(n.texts@[node].history.index() == next.index());
    assert(ready(next, n));
    assert(aligned(next, n));
    assert(linked((*next, *n), seq![op.id], op.id.sequence));

    // The initial patch owns every chunk and no deletion marks exist yet.
    let m = n.texts@[node].state.union.runs@;
    assert forall|k: ElementId| #[trigger] m.contains_key(k) implies {
        &&& changes(next, m[k].first.insertion, node)
        &&& forall|id: OperationId| #[trigger] m[k].deletions@.contains(id) ==>
            changes(next, id, node)
    } by {
        assert(crate::registration::piece(k, m[k], body, op.id.sequence));
        assert(m[k].first.insertion == op.id);
    }
}
}
