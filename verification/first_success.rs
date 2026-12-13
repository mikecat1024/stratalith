use crate::element::{ElementId, OperationId, TextEdit, TextOperation};
use vstd::prelude::*;

verus! {
pub(crate) open spec fn inserted(op: TextOperation) -> Seq<char> {
    match op.edit {
        TextEdit::Replace { text, .. } => text@,
        TextEdit::SetUndone { .. } => seq![],
    }
}

pub(crate) open spec fn anchor(op: TextOperation) -> Option<ElementId> {
    match op.edit {
        TextEdit::Replace { insert_after, text, .. } =>
            if text@.len() > 0 { insert_after } else { None },
        TextEdit::SetUndone { .. } => None,
    }
}

pub(crate) open spec fn eligible(attempt: (&TextOperation, bool)) -> bool {
    attempt.1 && inserted(*attempt.0).len() <= u32::MAX as int + 1
}

// The first successful attempt depends only on the input prefix.
pub(crate) open spec fn first(attempts: Seq<(&TextOperation, bool)>, i: int) -> bool {
    &&& 0 <= i < attempts.len()
    &&& eligible(attempts[i])
    &&& forall|j: int| 0 <= j < i && eligible(#[trigger] attempts[j]) ==>
        attempts[j].0.id != attempts[i].0.id
}

pub(crate) open spec fn anchored(attempts: Seq<(&TextOperation, bool)>) -> bool {
    forall|i: int| #[trigger] first(attempts, i) ==> match anchor(*attempts[i].0) {
        None => true,
        Some(id) => exists|j: int| 0 <= j < i && #[trigger] first(attempts, j)
            && attempts[j].0.id == id.insertion
            && id.character < inserted(*attempts[j].0).len(),
    }
}

pub(crate) open spec fn selected(
    attempts: Seq<(&TextOperation, bool)>, n: int, committed: Map<OperationId, TextOperation>,
) -> bool {
    &&& 0 <= n <= attempts.len()
    &&& forall|i: int| 0 <= i < n && eligible(#[trigger] attempts[i]) ==>
        committed.contains_key(attempts[i].0.id)
    &&& forall|id: OperationId| #[trigger] committed.contains_key(id) ==>
        exists|i: int| 0 <= i < n && #[trigger] first(attempts, i)
            && attempts[i].0.id == id && *attempts[i].0 == committed[id]
}

pub(crate) proof fn empty(attempts: Seq<(&TextOperation, bool)>)
    ensures selected(attempts, 0, Map::empty()),
{}

pub(crate) proof fn ready(
    attempts: Seq<(&TextOperation, bool)>, n: int,
    committed: Map<OperationId, TextOperation>, id: ElementId,
)
    requires anchored(attempts), selected(attempts, n, committed), 0 <= n < attempts.len(),
        eligible(attempts[n]), !committed.contains_key(attempts[n].0.id),
        anchor(*attempts[n].0) == Some(id),
    ensures committed.contains_key(id.insertion),
        id.character < inserted(committed[id.insertion]).len(),
{
    assert(first(attempts, n));
    let j = choose|j: int| 0 <= j < n && #[trigger] first(attempts, j)
        && attempts[j].0.id == id.insertion && id.character < inserted(*attempts[j].0).len();
    assert(committed.contains_key(id.insertion));
    let i = choose|i: int| 0 <= i < n && #[trigger] first(attempts, i)
        && attempts[i].0.id == id.insertion && *attempts[i].0 == committed[id.insertion];
    assert(i == j);
}

pub(crate) proof fn advance(
    attempts: Seq<(&TextOperation, bool)>, n: int, committed: Map<OperationId, TextOperation>,
)
    requires 0 <= n < attempts.len(), selected(attempts, n, committed),
    ensures selected(attempts, n+1,
        if !committed.contains_key(attempts[n].0.id) && eligible(attempts[n]) {
            committed.insert(attempts[n].0.id, *attempts[n].0)
        } else { committed }),
{
    let op = *attempts[n].0;
    if !committed.contains_key(op.id) && eligible(attempts[n]) {
        assert(first(attempts, n));
        let updated = committed.insert(op.id, op);
        assert forall|id: OperationId| #[trigger] updated.contains_key(id) implies
            exists|i: int| 0 <= i < n+1 && #[trigger] first(attempts, i)
                && attempts[i].0.id == id && *attempts[i].0 == updated[id] by {
            if id == op.id {
                assert(updated[id] == *attempts[n].0);
            } else {
                assert(committed.contains_key(id));
                let i = choose|i: int| 0 <= i < n && #[trigger] first(attempts, i)
                    && attempts[i].0.id == id && *attempts[i].0 == committed[id];
                assert(i < n+1 && *attempts[i].0 == updated[id]);
            }
        }
    }
}
}
