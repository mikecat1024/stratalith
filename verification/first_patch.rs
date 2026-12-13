use crate::{
    DocumentEdit, DocumentOperation, NodeEdit, OperationId, TextEdit,
    document_log::{Log, indexed}, targets,
};
use vstd::prelude::*;

verus! {
pub(crate) open spec fn insertion(edit: NodeEdit, node: OperationId, text: Seq<char>) -> bool {
    edit matches NodeEdit::Text {
        node: n,
        edit: TextEdit::Replace { insert_after: None, deletes, text: content },
    } && n == node && deletes@.len() == 0 && content@ == text
}

// Structural edits may precede or follow the single text insertion.
pub(crate) open spec fn at(
    xs: Seq<NodeEdit>, i: int, node: OperationId, text: Seq<char>,
) -> bool {
    &&& 0 <= i < xs.len()
    &&& insertion(xs[i], node, text)
    &&& forall|j: int| 0 <= j < xs.len() && j != i ==> !((#[trigger] xs[j]) is Text)
}

pub(crate) open spec fn one(xs: Seq<NodeEdit>, node: OperationId, text: Seq<char>) -> bool {
    exists|i: int| #[trigger] at(xs, i, node, text)
}

// Header validation is independent of the text carried by the patch.
pub(crate) open spec fn initial(
    op: DocumentOperation, node: OperationId, text: Seq<char>,
) -> bool {
    op.edit matches DocumentEdit::Patch(edits) && one(edits@, node, text)
}

pub(crate) proof fn created(xs: Seq<NodeEdit>, node: OperationId, text: Seq<char>)
    requires xs.len() == 3, xs[0] is Place, xs[1] is Kind, insertion(xs[2], node, text),
    ensures one(xs, node, text),
{
    assert(at(xs, 2, node, text));
}

proof fn only_target(xs: Seq<NodeEdit>, node: OperationId, text: Seq<char>, n: OperationId)
    requires one(xs, node, text),
    ensures targets::seen(xs, xs.len() as int, |e: NodeEdit| targets::touches(e, n)) == (n == node),
{
    let i = choose|i: int| #[trigger] at(xs, i, node, text);
    assert(targets::touches(xs[i], n) == (n == node));
    if targets::seen(xs, xs.len() as int, |e: NodeEdit| targets::touches(e, n)) {
        let j = choose|j: int| 0 <= j < xs.len() && targets::touches(#[trigger] xs[j], n);
        assert(j == i);
    }
}

pub(crate) proof fn committed(
    log: &Log, next: &Log, op: DocumentOperation, node: OperationId, text: Seq<char>,
)
    requires
        indexed(log), log.entries().len() == 0, initial(op, node, text),
        log.appended(next, op.id, &op), next.valid(),
    ensures
        indexed(next), initial(next.entries().last(), node, text),
        next.entries().last().id == op.id,
        forall|t: OperationId, n: OperationId| #[trigger] targets::changes(next, t, n)
            == (t == op.id && n == node),
{
    let stored = next.entries().last();
    assert(next.entries().len() == 1);
    assert(next.entries()[0] == stored);
    assert(stored.id == op.id);
    if let (DocumentEdit::Patch(xs), DocumentEdit::Patch(ys)) = (op.edit, stored.edit) {
        let i = choose|i: int| #[trigger] at(xs@, i, node, text);
        assert(cloned(xs@[i], ys@[i]));
        assert forall|j: int| 0 <= j < ys.len() && j != i implies !((#[trigger] ys@[j]) is Text) by {
            assert(cloned(xs@[j], ys@[j]));
            assert(!(xs@[j] is Text));
        }
        assert(at(ys@, i, node, text));
    }
    assert(initial(stored, node, text));
    assert forall|t: OperationId| #[trigger] next.index().contains_key(t) == (t == op.id) by {
        assert(!log.index().contains_key(t));
    }
    assert(indexed(next));
    assert forall|t: OperationId, n: OperationId| #[trigger] targets::changes(next, t, n)
        == (t == op.id && n == node) by {
        if t == op.id {
            assert(next.index()[t] == 0);
            if let DocumentEdit::Patch(edits) = stored.edit {
                only_target(edits@, node, text, n);
            }
        }
    }
}
}
