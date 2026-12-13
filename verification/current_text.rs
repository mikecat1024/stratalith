use crate::{
    EditError, NodeKind, NodeMap, OperationId, builtin::CARET_PARAGRAPH,
    availability::{finish, reached}, dispatch::ChangeSet, kind,
    materialize::rendered, numbering::cursor, propose::Sites, reconstruct::{rebuilt, updated},
    replay_layout::walk::keys, replica_write::Projection,
    stream::{Source, materialized, source, stopped, value}, text_reads::{Texts, body},
};
use vstd::prelude::*;

verus! {
pub(crate) open spec fn matches_replica(
    texts: &Texts, key: OperationId, original: NodeKind, result: NodeKind,
) -> bool {
    match original {
        NodeKind::Text(_) | NodeKind::Code(_) | NodeKind::CodeBlock(_) =>
            exists|v: Option<String>| #[trigger] body(texts, key, v) && result == rendered(original, v),
        _ => result == original,
    }
}

pub(crate) open spec fn at(
    texts: &Texts, sites: Sites, src: Source, values: Seq<NodeKind>, i: int,
) -> bool {
    let key = sites[i].0;
    src.contains_key(key) && matches_replica(texts, key, src[key], values[i])
}

pub(crate) open spec fn current(
    texts: &Texts, sites: Sites, src: Source, values: Seq<NodeKind>,
) -> bool {
    &&& values.len() == sites.len()
    &&& forall|i: int| 0 <= i < sites.len() ==> #[trigger] at(texts, sites, src, values, i)
}

#[verifier::prophetic]
pub(crate) open spec fn reads<G: Fn(OperationId) -> Option<String>>(texts: &Texts, read: G) -> bool {
    forall|k: OperationId, v: Option<String>| #[trigger] read.ensures((k,), v) ==> body(texts, k, v)
}

pub(crate) proof fn fetched<G: Fn(OperationId) -> Option<String>>(
    texts: &Texts, read: G, sites: Sites, src: Source, values: Seq<NodeKind>,
)
    requires reads(texts, read), materialized(read, sites, src, values),
    ensures current(texts, sites, src, values),
{
    assert(values.len() == sites.len());
    assert forall|i: int| 0 <= i < sites.len() implies
        #[trigger] at(texts, sites, src, values, i) by {
        let key = sites[i].0;
        assert(value(read, sites, src, values, i));
        match src[key] {
            NodeKind::Text(_) | NodeKind::Code(_) | NodeKind::CodeBlock(_) => {
                let v = choose|v: Option<String>| #[trigger] read.ensures((key,), v)
                    && values[i] == rendered(src[key], v);
                assert(body(texts, key, v));
            },
            _ => {},
        }
    }
}

type Answer = Result<Option<ChangeSet>, EditError>;

pub(crate) open spec fn result(
    before: Projection, after: Projection, old_ids: NodeMap, ids: NodeMap,
    texts: &Texts, sites: Sites, kinds: Source, flag: bool, answer: Answer,
) -> bool {
    let src = source(kinds, flag);
    &&& crate::projection_trace::consistent(crate::projection_trace::state(after))
    &&& after.can_stage() && crate::visible_install::aligned(crate::projection_trace::state(after), ids)
    &&& (answer matches Err(e) && stopped(before, sites, src, e)
        && cursor(before, keys(sites), sites.len() as int) > u64::MAX && after == before && ids == old_ids)
        || (exists|values: Seq<NodeKind>| #[trigger] current(texts, sites, src, values)
            && rebuilt(before, after, old_ids, ids, sites, values, answer)
            && (flag ==> values.len() > 0 && values.last() == NodeKind::Paragraph(kind::Paragraph)))
}

pub(crate) proof fn connect<G: Fn(OperationId) -> Option<String>>(
    before: Projection, after: Projection, old_ids: NodeMap, ids: NodeMap,
    texts: &Texts, sites: Sites, kinds: Source, flag: bool, read: G, answer: Answer,
)
    requires
        reads(texts, read),
        updated(before, after, old_ids, ids, sites, source(kinds, flag), read, answer),
        flag ==> sites.len() > 0 && sites.last() == (CARET_PARAGRAPH, None),
        forall|i: int| 0 <= i < sites.len() ==> source(kinds, flag).contains_key((#[trigger] sites[i]).0),
    ensures result(before, after, old_ids, ids, texts, sites, kinds, flag, answer),
{
    let src = source(kinds, flag);
    if answer.is_ok() || cursor(before, keys(sites), sites.len() as int) <= u64::MAX {
        finish(before, after, old_ids, ids, sites, flag, kinds, read, answer);
    }
    if reached(before, after, old_ids, ids, sites, kinds, flag, read, answer) {
        let values = choose|values: Seq<NodeKind>| {
            &&& #[trigger] materialized(read, sites, src, values)
            &&& rebuilt(before, after, old_ids, ids, sites, values, answer)
            &&& flag ==> values.len() > 0 && values.last() == NodeKind::Paragraph(kind::Paragraph)
        };
        fetched(texts, read, sites, src, values);
    } else if let Err(e) = answer {
        if !(stopped(before, sites, src, e) && after == before && old_ids == ids) {
            let vs = choose|vs: Seq<NodeKind>| #[trigger] materialized(read, sites, src, vs)
                && rebuilt(before, after, old_ids, ids, sites, vs, answer);
            if flag { crate::availability::repaired(read, sites, kinds, vs); }
            assert(reached(before, after, old_ids, ids, sites, kinds, flag, read, answer));
        }
    }
}
}
