use crate::OperationId;
use crate::document_render::{keep, updated_step};
use crate::document_trace::{valid, State};
use crate::{first_run, reindex, scalar_render, scalar_text, targets};
use vstd::prelude::*;

verus! {
pub(crate) open spec fn seeded(
    s: State, id: OperationId, node: OperationId, text: Seq<char>,
) -> bool {
    let u = &s.1.texts@[node].state.union;
    &&& s.1.texts@.contains_key(node)
    &&& first_run::seeded(u.runs@, u.roots@, id, id.sequence, text)
}

pub(crate) proof fn display(s: State, id: OperationId, node: OperationId, text: Seq<char>)
    requires valid(s), seeded(s, id, node, text), targets::changes(&s.0, id, node),
    ensures ({
        let state = &s.1.texts@[node].state;
        let u = &state.union;
        let expected = if s.1.undone.inactive(id) { seq![] } else { text };
        &&& s.1.texts@[node].rendered() == expected
        &&& s.1.texts@[node].visible_ids() == Seq::new(expected.len(), |i: int|
            crate::ElementId { insertion: id, character: i as u32 })
        &&& reindex::rendered(u.runs@, u.order@, u.order@.len() as int) == expected
        &&& scalar_text::text(u.runs@, u.roots@, &state.undone_groups) == expected
    }),
{
    let state = &s.1.texts@[node].state;
    let u = &state.union;
    assert(state.undone_groups.latest(id) == s.1.undone.latest(id));
    first_run::display(u.runs@, u.roots@, id, id.sequence, text, &state.undone_groups);
    scalar_render::exact(u.runs@, u.roots@, &state.undone_groups, u.order@);
    crate::text_replica::validity(&s.1.texts@[node]);
    crate::text_replica::rendering(&s.1.texts@[node]);
    if s.1.undone.inactive(id) {
        assert(s.1.texts@[node].visible_ids() =~= Seq::new(0, |i: int|
            crate::ElementId { insertion: id, character: i as u32 }));
    }
}

pub(crate) proof fn advance(
    a: State, b: State, id: OperationId, node: OperationId, text: Seq<char>,
)
    requires valid(a), seeded(a, id, node, text), updated_step(a, b),
    ensures seeded(b, id, node, text),
{
    keep(a, b);
}
}
