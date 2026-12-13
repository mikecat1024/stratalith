use crate::{
    Edit, EditError, NodeKind, NodeMap, OperationId, availability::{backed, connect, reached}, diff_budget::amount,
    diff_order::{order, placed}, diff_result::{conclude, exact}, dispatch::ChangeSet,
    materialize::Kinds, numbering::{cursor, prefix}, plan::update,
    projection_trace::{consistent, effect, record_effect, reply, state},
    propose::{Sites, prepared}, replay_layout::{Move, generated, replay, walk::{Site, keys, ordered}},
    replica_write::{Destination, Projection}, stream::{Source, materialized, source, stopped},
    structural_width::{budget, fits}, visible_install::{aligned, installed, retains},
};
use vstd::{prelude::*, std_specs::btree::btree_map_wf};

verus! {
type Answer = Result<Option<ChangeSet>, EditError>;

// Once all sites have been processed, the batch and proposed bindings
// witness the transition, including on a failed write.
pub(crate) open spec fn rebuilt(
    before: Projection, after: Projection, old_ids: NodeMap, ids: NodeMap,
    sites: Sites, kinds: Seq<NodeKind>, result: Answer,
) -> bool {
    let a = state(before);
    let b = state(after);
    let ks = keys(sites);
    &&& consistent(b) && after.can_stage() && aligned(b, ids)
    &&& result.is_ok() ==> exact(before, b, ids, sites, kinds)
    &&& result.is_ok() ==> forall|i: int| 0 <= i < sites.len() ==>
        #[trigger] placed(before, b, sites, i)
    &&& result.is_err() ==> {
        &&& old_ids == ids && a.1 == b.1
        &&& a.0.blocks@ == b.0.blocks@ && a.0.arena.nodes@ == b.0.arena.nodes@
        &&& a.0.arena.next_id == b.0.arena.next_id
    }
    &&& exists|xs: Seq<Edit>, proposed: NodeMap| {
        &&& #[trigger] prepared(before, sites, kinds, xs)
        &&& #[trigger] prefix(before, ks, sites.len() as int, proposed)
        &&& result.is_ok() ==> proposed == ids
        &&& match result {
            Ok(None) => xs.len() == 0 && a == b,
            Ok(Some(cs)) => xs.len() > 0 && effect(a, b, xs, proposed.keys(), Ok(cs.0@)),
            Err(e) => effect(a, b, xs, proposed.keys(), Err(e)),
        }
    }
}

// A failure to obtain a kind or allocate an ID stops before installation.
// A complete traversal has values witnessed by the actual text reads.
#[verifier::prophetic]
pub(crate) open spec fn updated<F: Fn(OperationId) -> Option<String>>(
    before: Projection, after: Projection, old_ids: NodeMap, ids: NodeMap,
    sites: Sites, src: Source, read: F, result: Answer,
) -> bool {
    &&& consistent(state(after)) && after.can_stage() && aligned(state(after), ids)
    &&& (result matches Err(e) && stopped(before, sites, src, e)
            && after == before && old_ids == ids)
        || (exists|values: Seq<NodeKind>| #[trigger] materialized(read, sites, src, values)
            && rebuilt(before, after, old_ids, ids, sites, values, result))
}

pub(crate) proof fn record(
    before: Projection, after: Projection, old_ids: NodeMap, active: NodeMap,
    sites: Sites, kinds: Seq<NodeKind>, edits: Seq<Edit>, ids: NodeMap, result: Answer,
)
    requires
        consistent(state(before)), before.can_stage(), aligned(state(before), old_ids),
        ordered(sites), prepared(before, sites, kinds, edits),
        prefix(before, keys(sites), sites.len() as int, ids),
        retains(state(before), edits, keys(sites)), fits(before.document, budget(edits, 0)),
        active == if result.is_ok() { ids } else { old_ids },
        if edits.len() == 0 {
            result == Ok(None) && before == after
        } else {
            result != Ok(None) && before.transition(after, edits, ids.keys(),
                match result { Ok(cs) => Ok(cs.unwrap()), Err(e) => Err(e) })
        },
    ensures rebuilt(before, after, old_ids, active, sites, kinds, result),
{
    let a = state(before);
    let b = state(after);
    if edits.len() > 0 {
        let answer = match result { Ok(cs) => Ok(cs.unwrap()), Err(e) => Err(e) };
        record_effect(before, after, edits, ids.keys(), answer, 0);
        assert(effect(a, b, edits, ids.keys(), reply(answer)));
    }
    match result {
        Ok(cs) => {
            let log = match cs { None => None, Some(changes) => Some(changes.0@) };
            installed(before, b, edits, keys(sites), ids, log);
            conclude(before, b, ids, sites, kinds, edits, log);
            order(before, b, ids, sites, kinds, edits, log);
        },
        Err(e) => {
            assert(effect(a, b, edits, ids.keys(), Err(e)));
            assert(a.1 == b.1 && a.0.arena.nodes@ == b.0.arena.nodes@);
            assert(aligned(b, active));
        },
    }
}

// Both replay paths feed the production update. There is no prior list
// of rendered values. The width condition covers possible complete reads.
pub(crate) fn reconstruct<F: Fn(Site) -> Option<bool>, G: Fn(OperationId) -> Option<String>>(
    target: &mut Destination<'_>, active: &mut NodeMap, ops: &[Move],
    accept: F, kinds: Kinds, read: G,
) -> (out: (Vec<Site>, bool, Answer))
    requires
        consistent(state(old(target).current())), btree_map_wf(&old(target).current().known),
        aligned(state(old(target).current()), *old(active)), btree_map_wf(&kinds),
        forall|s: Site| #[trigger] accept.requires((s,)),
        forall|k: OperationId| #[trigger] read.requires((k,)),
        forall|sites: Sites, b: bool, values: Seq<NodeKind>| generated(ops@, accept, sites, b)
            && #[trigger] materialized(read, sites, source(kinds@, b), values) ==>
            fits(old(target).current().document, amount(values, values.len() as int)),
    ensures
        final(target).compound() == old(target).compound(),
        final(target).published() == old(target).published(),
        old(target).compound() ==> final(target).owner() == old(target).owner(),
        ({
            let (sites, repaired, result) = out;
            &&& generated(ops@, accept, sites@, repaired)
            &&& updated(old(target).current(), final(target).current(), *old(active),
                *final(active), sites@, source(kinds@, repaired), read, result)
            &&& result.is_ok() || (backed(accept, kinds@)
                && cursor(old(target).current(), keys(sites@), sites.len() as int) <= u64::MAX)
                ==> reached(old(target).current(), final(target).current(), *old(active),
                    *final(active), sites@, kinds@, repaired, read, result)
        }),
{
    let (sites, repaired) = replay(ops, accept);
    let fresh = target.view().unissued_node_ids();
    let result = update(target, active, sites.as_slice(), kinds, repaired, fresh, &read);
    proof {
        let view = old(target).current();
        if result.is_ok() || (backed(accept, kinds@)
            && cursor(view, keys(sites@), sites.len() as int) <= u64::MAX) {
            connect(view, target.current(), *old(active), *active, ops@, accept,
                sites@, repaired, kinds@, read, result);
        }
    }
    (sites, repaired, result)
}
}
