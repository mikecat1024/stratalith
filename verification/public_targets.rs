use crate::{
    Affinity, Document, Edit, NodeId, mixed::{self, code_node},
    plain::{self, inline_code, leaf, metadata, plain}, typing, wrap::sound,
};
use vstd::prelude::*;

verus! {
pub(crate) open spec fn tracks(a: Document, b: Document) -> bool {
    forall|id: NodeId| #[trigger] plain(a, id) ==> {
        &&& plain(b, id) && leaf(b, id) == leaf(a, id)
        &&& metadata(a, b, id) && code_node(a, id) == code_node(b, id)
    }
}

pub(crate) proof fn compose(a: Document, b: Document, c: Document)
    requires tracks(a, b), tracks(b, c),
    ensures tracks(a, c),
{
    assert forall|id: NodeId| #[trigger] plain(a, id) implies metadata(a, c, id) by {
        assert(plain(b, id) && metadata(b, c, id));
    }
}

pub(crate) proof fn after_plain(a: Document, b: Document, es: Seq<Edit>)
    requires sound(a), sound(b), plain::result(a, b, es),
    ensures tracks(a, b),
{}

// A downstream insertion at the end of inline code changes its target.
// Restrict this trace to requests whose target is independent of text length.
pub(crate) open spec fn supported(doc: Document, es: Seq<Edit>) -> bool {
    ||| mixed::code_batch(doc, es) && forall|i: int| 0 <= i < es.len() ==>
        !(#[trigger] es[i] is ReplaceNodeText)
    ||| plain::batch(doc, es) && forall|i: int| 0 <= i < es.len() ==> match #[trigger] es[i] {
        Edit::InsertText { at, .. } => !inline_code(doc, at.block) || at.affinity == Affinity::Upstream,
        _ => true,
    }
}

pub(crate) proof fn transfer(a: Document, b: Document, es: Seq<Edit>)
    requires tracks(a, b), supported(a, es),
    ensures supported(b, es),
{
    if mixed::code_batch(a, es) {
        assert forall|i: int| 0 <= i < es.len() implies match typing::insertion(#[trigger] es[i]) {
            Some((at, _)) => typing::code(b, at),
            None => match es[i] {
                Edit::Delete(span) => mixed::code_range(b, span),
                _ => crate::wrapping::only_wrap(es[i]),
            },
        } by {
            assert(!(es[i] is ReplaceNodeText));
            if let Some((at, _)) = typing::insertion(es[i]) {
                assert(plain(a, at.block));
            } else if let Edit::Delete(span) = es[i] {
                assert(plain(a, span.anchor.block));
            }
        }
    } else {
        assert forall|i: int| 0 <= i < es.len() implies match #[trigger] es[i] {
            Edit::InsertText { at, .. } => plain(b, at.block)
                && (!inline_code(b, at.block) || at.affinity == Affinity::Upstream),
            Edit::InsertHardBreak(at) => code_node(b, at.block),
            _ => false,
        } by {
            if let Edit::InsertHardBreak(at) = es[i] { assert(plain(a, at.block)); }
        }
    }
}
}
