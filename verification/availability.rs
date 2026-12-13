use crate::{
    EditError, NodeKind, OperationId, builtin::CARET_PARAGRAPH, kind, numbering::cursor,
    propose::Sites, replay_layout::{Move, accepted_sites, generated, walk::{Site, keys}},
    replica_write::Projection, stream::{Source, materialized, rejected, source, stopped, value},
};
use vstd::prelude::*;

verus! {
// Independently of the diff, check the recorded kinds and count new IDs
// over the entire requested sequence. Hidden IDs cost no fresh numbers.
pub(crate) open spec fn ready(view: Projection, sites: Sites, src: Source) -> bool {
    &&& cursor(view, keys(sites), sites.len() as int) <= u64::MAX
    &&& forall|i: int| 0 <= i < sites.len() ==> src.contains_key((#[trigger] sites[i]).0)
}

proof fn monotone(view: Projection, keys: Seq<OperationId>, a: int, b: int)
    requires 0 <= a <= b <= keys.len(),
    ensures cursor(view, keys, a) <= cursor(view, keys, b),
    decreases b-a,
{
    if a < b { monotone(view, keys, a, b-1); }
}

pub(crate) proof fn incomplete(view: Projection, sites: Sites, src: Source, e: EditError)
    requires stopped(view, sites, src, e),
    ensures !ready(view, sites, src),
{
    let i = choose|i: int| 0 <= i < sites.len() && #[trigger] rejected(view, sites, src, i, e);
    if src.contains_key(sites[i].0) {
        let ks = keys(sites);
        assert(ks[i] == sites[i].0);
        assert(cursor(view, ks, i+1) == u64::MAX as int + 1);
        monotone(view, ks, i+1, sites.len() as int);
    }
}

pub(crate) proof fn complete<F: Fn(OperationId) -> Option<String>>(
    view: Projection, sites: Sites, src: Source, read: F, values: Seq<NodeKind>,
)
    requires materialized(read, sites, src, values),
        cursor(view, keys(sites), sites.len() as int) <= u64::MAX,
    ensures ready(view, sites, src),
{
    assert forall|i: int| 0 <= i < sites.len() implies src.contains_key((#[trigger] sites[i]).0) by {
        assert(value(read, sites, src, values, i));
    }
}

// The log reader need only justify a kind for sites it accepts. Repair
// can add a new key that did not occur in the recorded kind table.
#[verifier::prophetic]
pub(crate) open spec fn backed<F: Fn(Site) -> Option<bool>>(accept: F, kinds: Source) -> bool {
    forall|s: Site, b: bool| #[trigger] accept.ensures((s,), Some(b)) ==> kinds.contains_key(s.0)
}

pub(crate) proof fn from_walk<F: Fn(Site) -> Option<bool>>(
    view: Projection, ops: Seq<Move>, accept: F, sites: Sites, flag: bool, kinds: Source,
)
    requires generated(ops, accept, sites, flag), backed(accept, kinds),
        cursor(view, keys(sites), sites.len() as int) <= u64::MAX,
    ensures ready(view, sites, source(kinds, flag)),
{
    accepted_sites::covered(ops, accept, sites, flag);
    let src = source(kinds, flag);
    assert forall|i: int| 0 <= i < sites.len() implies src.contains_key((#[trigger] sites[i]).0) by {
        if !flag || sites[i].0 != CARET_PARAGRAPH {
            assert(accepted_sites::accepted(accept, sites[i]));
            let b = choose|b: bool| #[trigger] accept.ensures((sites[i],), Some(b));
            assert(kinds.contains_key(sites[i].0));
        }
    }
}

pub(crate) proof fn repaired<F: Fn(OperationId) -> Option<String>>(
    read: F, sites: Sites, kinds: Source, values: Seq<NodeKind>,
)
    requires sites.len() > 0, sites.last() == (CARET_PARAGRAPH, None),
        materialized(read, sites, source(kinds, true), values),
    ensures values.last() == NodeKind::Paragraph(kind::Paragraph),
{
    assert(value(read, sites, source(kinds, true), values, sites.len()-1));
}
}

verus! {
// Sufficient inputs for the planning phase do not imply the transaction
// accepts the resulting shape. Even on a write error we can identify the
// kinds, the proposed edit sequence and the failure transition.
#[verifier::prophetic]
pub(crate) open spec fn reached<F: Fn(OperationId) -> Option<String>>(
    before: Projection, after: Projection, old_ids: crate::NodeMap, ids: crate::NodeMap,
    sites: Sites, kinds: Source, flag: bool, read: F,
    result: Result<Option<crate::dispatch::ChangeSet>, EditError>,
) -> bool {
    exists|values: Seq<NodeKind>| {
        &&& #[trigger] materialized(read, sites, source(kinds, flag), values)
        &&& crate::reconstruct::rebuilt(before, after, old_ids, ids, sites, values, result)
        &&& flag ==> values.len() > 0 && values.last() == NodeKind::Paragraph(kind::Paragraph)
    }
}

pub(crate) proof fn connect<F: Fn(Site) -> Option<bool>, G: Fn(OperationId) -> Option<String>>(
    before: Projection, after: Projection, old_ids: crate::NodeMap, ids: crate::NodeMap,
    ops: Seq<Move>, accept: F, sites: Sites, flag: bool, kinds: Source, read: G,
    result: Result<Option<crate::dispatch::ChangeSet>, EditError>,
)
    requires
        generated(ops, accept, sites, flag),
        crate::reconstruct::updated(before, after, old_ids, ids, sites, source(kinds, flag), read, result),
        result.is_ok() || (backed(accept, kinds)
            && cursor(before, keys(sites), sites.len() as int) <= u64::MAX),
    ensures reached(before, after, old_ids, ids, sites, kinds, flag, read, result),
{
    if result.is_err() { from_walk(before, ops, accept, sites, flag, kinds); }
    if flag { accepted_sites::covered(ops, accept, sites, flag); }
    finish(before, after, old_ids, ids, sites, flag, kinds, read, result);
}

pub(crate) proof fn finish<G: Fn(OperationId) -> Option<String>>(
    before: Projection, after: Projection, old_ids: crate::NodeMap, ids: crate::NodeMap,
    sites: Sites, flag: bool, kinds: Source, read: G,
    result: Result<Option<crate::dispatch::ChangeSet>, EditError>,
)
    requires
        crate::reconstruct::updated(before, after, old_ids, ids, sites, source(kinds, flag), read, result),
        result.is_ok() || ready(before, sites, source(kinds, flag)),
        flag ==> sites.len() > 0 && sites.last() == (CARET_PARAGRAPH, None),
    ensures reached(before, after, old_ids, ids, sites, kinds, flag, read, result),
{
    let src = source(kinds, flag);
    if let Err(e) = result {
        if stopped(before, sites, src, e) { incomplete(before, sites, src, e); }
    }
    let vs = choose|vs: Seq<NodeKind>| #[trigger] materialized(read, sites, src, vs)
        && crate::reconstruct::rebuilt(before, after, old_ids, ids, sites, vs, result);
    if flag { repaired(read, sites, kinds, vs); }
}
}
