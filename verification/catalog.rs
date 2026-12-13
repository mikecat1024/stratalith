use crate::{
    DocumentEdit, DocumentOperation, NodeEdit, NodeKind, OperationId,
    builtin::{FIRST_TEXT, ROOT_PARAGRAPH}, kind, replay_layout::Move,
};
use vstd::prelude::*;

verus! {
pub(crate) type Table = Map<OperationId, NodeKind>;
pub(crate) type State = (Table, Set<OperationId>, Seq<Move>);

pub(crate) open spec fn initial(kinds: Table) -> bool {
    &&& kinds.dom() == set![ROOT_PARAGRAPH, FIRST_TEXT]
    &&& kinds[ROOT_PARAGRAPH] == NodeKind::Paragraph(kind::Paragraph)
    &&& kinds[FIRST_TEXT] matches NodeKind::Text(t) && t.0@.len() == 0
}

pub(crate) open spec fn seed(kinds: Table) -> State {
    (kinds, set![FIRST_TEXT], seq![])
}

// An inactive first definition supplies a hidden anchor. A later inactive
// definition cannot overwrite a recorded kind or change its visibility.
// An active definition reopens the key even after an earlier removal.
pub(crate) open spec fn step(s: State, edit: NodeEdit, active: bool) -> State {
    let (kinds, removed, ops) = s;
    match edit {
        NodeEdit::Kind { node, kind } => {
            if active {
                (kinds.insert(node, kind), removed.remove(node), ops)
            } else if !kinds.contains_key(node) {
                (kinds.insert(node, kind), removed.insert(node), ops)
            } else { s }
        },
        NodeEdit::Remove(node) if active => (kinds, removed.insert(node), ops),
        NodeEdit::Place { node, parent, after } => (kinds, removed,
            ops.push((node, parent, after, active))),
        _ => s,
    }
}

pub(crate) open spec fn patch(s: State, edits: Seq<NodeEdit>, active: bool, n: int) -> State
    recommends 0 <= n <= edits.len(),
    decreases n,
{
    if n <= 0 { s }
    else { step(patch(s, edits, active, n-1), edits[n-1], active) }
}

// The caller determines activity from the whole log before replay.
// A SetUndone record itself carries no structural patch.
pub(crate) open spec fn applied(s: State, op: DocumentOperation, active: bool) -> State {
    match op.edit {
        DocumentEdit::Patch(edits) => patch(s, edits@, active, edits.len() as int),
        DocumentEdit::SetUndone { .. } => s,
    }
}

pub(crate) type Events = Seq<(DocumentOperation, bool)>;

pub(crate) open spec fn replay(kinds: Table, events: Events, n: int) -> State
    recommends 0 <= n <= events.len(),
    decreases n,
{
    if n <= 0 { seed(kinds) }
    else { applied(replay(kinds, events, n-1), events[n-1].0, events[n-1].1) }
}
}
