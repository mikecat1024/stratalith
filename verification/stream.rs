use crate::{
    DocumentError, Edit, EditError, NodeKind, NodeMap, OperationId, PositionError,
    builtin::CARET_PARAGRAPH, diff_budget::amount, kind, materialize::supplied,
    numbering::{cursor, prefix}, projection_trace::state, propose::{Sites, prepared},
    replay_layout::walk::{keys, ordered}, replica_write::Projection,
    structural_width::budget, visible_install::retains,
};
use vstd::prelude::*;

verus! {
pub(crate) type Source = Map<OperationId, NodeKind>;

// The repair flag changes one key, even when the prior kind was different.
pub(crate) open spec fn source(before: Source, repaired: bool) -> Source {
    if repaired { before.insert(CARET_PARAGRAPH, NodeKind::Paragraph(kind::Paragraph)) }
    else { before }
}

#[verifier::prophetic]
pub(crate) open spec fn value<F: Fn(OperationId) -> Option<String>>(
    read: F, sites: Sites, src: Source, values: Seq<NodeKind>, i: int,
) -> bool {
    let key = sites[i].0;
    src.contains_key(key) && supplied(read, key, src[key], values[i])
}

#[verifier::prophetic]
pub(crate) open spec fn materialized<F: Fn(OperationId) -> Option<String>>(
    read: F, sites: Sites, src: Source, values: Seq<NodeKind>,
) -> bool {
    &&& values.len() == sites.len()
    &&& forall|i: int| 0 <= i < sites.len() ==> #[trigger] value(read, sites, src, values, i)
}

// Consuming the current value cannot affect any future visit. Compare
// absence as well as presence so that a missing kind remains detectable.
pub(crate) open spec fn available(src: Source, rest: Source, key: OperationId) -> bool {
    &&& rest.contains_key(key) == src.contains_key(key)
    &&& src.contains_key(key) ==> rest[key] == src[key]
}

#[verifier::prophetic]
pub(crate) open spec fn consumed<F: Fn(OperationId) -> Option<String>>(
    read: F, sites: Sites, src: Source, rest: Source, values: Seq<NodeKind>, n: int,
) -> bool {
    &&& values.len() == n
    &&& forall|i: int| 0 <= i < n ==> #[trigger] value(read, sites, src, values, i)
    &&& forall|i: int| n <= i < sites.len() ==> available(src, rest, (#[trigger] sites[i]).0)
}

pub(crate) proof fn advance<F: Fn(OperationId) -> Option<String>>(
    read: F, sites: Sites, src: Source, rest: Source, values: Seq<NodeKind>, n: int, kind: NodeKind,
)
    requires
        ordered(sites), 0 <= n < sites.len(), consumed(read, sites, src, rest, values, n),
        rest.contains_key(sites[n].0), supplied(read, sites[n].0, rest[sites[n].0], kind),
    ensures consumed(read, sites, src, rest.remove(sites[n].0), values.push(kind), n+1),
{
    let next = rest.remove(sites[n].0);
    assert(available(src, rest, sites[n].0));
    assert forall|i: int| 0 <= i < n+1 implies
        #[trigger] value(read, sites, src, values.push(kind), i) by {
        if i < n { assert(value(read, sites, src, values, i)); }
    }
    assert forall|i: int| n+1 <= i < sites.len() implies
        available(src, next, (#[trigger] sites[i]).0) by {
        assert(keys(sites)[n] != keys(sites)[i]);
        assert(keys(sites)[i] == sites[i].0);
    }
}

// The error belongs to the first site that cannot be processed. All
// earlier sites have kinds and a valid ID assignment. Look up the kind
// before requesting a number, including when the allocator is exhausted.
pub(crate) open spec fn rejected(
    view: Projection, sites: Sites, src: Source, i: int, error: EditError,
) -> bool {
    let ks = keys(sites);
    &&& forall|j: int| 0 <= j < i ==> src.contains_key((#[trigger] sites[j]).0)
    &&& exists|ids: NodeMap| #[trigger] prefix(view, ks, i, ids)
    &&& if !src.contains_key(sites[i].0) {
        error == EditError::Position(PositionError::UnrepresentableDocument)
    } else {
        &&& error == EditError::Document(DocumentError::NodeIdExhausted)
        &&& cursor(view, ks, i) == u64::MAX && view.lookup(sites[i].0).is_none()
    }
}

pub(crate) open spec fn stopped(
    view: Projection, sites: Sites, src: Source, error: EditError,
) -> bool {
    exists|i: int| 0 <= i < sites.len() && #[trigger] rejected(view, sites, src, i, error)
}

pub(crate) proof fn reject<F: Fn(OperationId) -> Option<String>>(
    view: Projection, sites: Sites, src: Source, rest: Source, read: F,
    values: Seq<NodeKind>, i: int, ids: NodeMap, error: EditError,
)
    requires
        0 <= i < sites.len(), consumed(read, sites, src, rest, values, i),
        prefix(view, keys(sites), i, ids),
        if rest.contains_key(sites[i].0) {
            &&& error == EditError::Document(DocumentError::NodeIdExhausted)
            &&& cursor(view, keys(sites), i) == u64::MAX && view.lookup(sites[i].0).is_none()
        } else {
            error == EditError::Position(PositionError::UnrepresentableDocument)
        },
    ensures stopped(view, sites, src, error),
{
    assert forall|j: int| 0 <= j < i implies src.contains_key((#[trigger] sites[j]).0) by {
        assert(value(read, sites, src, values, j));
    }
    assert(available(src, rest, sites[i].0));
    assert(rejected(view, sites, src, i, error));
}

#[verifier::prophetic]
pub(crate) open spec fn planned<F: Fn(OperationId) -> Option<String>>(
    view: Projection, sites: Sites, src: Source, read: F, edits: Seq<Edit>, ids: NodeMap,
) -> bool {
    &&& prefix(view, keys(sites), sites.len() as int, ids)
    &&& retains(state(view), edits, keys(sites))
    &&& exists|values: Seq<NodeKind>| {
        &&& #[trigger] materialized(read, sites, src, values)
        &&& prepared(view, sites, values, edits)
        &&& budget(edits, 0) <= amount(values, values.len() as int)
    }
}
}
