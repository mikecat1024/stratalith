use crate::{
    DocumentError, Edit, EditError, NodeKind, NodeMap, diff_budget::amount,
    diff_order::{order, placed}, diff_result::{conclude, exact},
    dispatch::ChangeSet, numbering::{cursor, prefix}, projection_trace::{consistent, effect, state},
    propose::{Sites, build, prepared}, replay_layout::{Move, generated, replay, walk::{Site, keys, ordered}},
    replica_write::{Destination, Projection}, structural_width::{budget, fits, narrow},
    visible_install::{aligned, install},
};
use vstd::{prelude::*, std_specs::btree::btree_map_wf};

verus! {
type Answer = Result<Option<ChangeSet>, EditError>;

// The diff and proposed bindings are witnesses, including on a failed
// write. Exhaustion can reject a traversal before any write is attempted.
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
    &&& (result == Err(EditError::Document(DocumentError::NodeIdExhausted)) && a == b &&
        (exists|i: int| 0 <= i < sites.len() && #[trigger] cursor(before, ks, i) == u64::MAX
            && before.lookup(sites[i].0).is_none()))
        || (exists|xs: Seq<Edit>, proposed: NodeMap| {
            &&& #[trigger] prepared(before, sites, kinds, xs)
            &&& #[trigger] prefix(before, ks, sites.len() as int, proposed)
            &&& result.is_ok() ==> proposed == ids
            &&& match result {
                Ok(None) => xs.len() == 0 && a == b,
                Ok(Some(cs)) => xs.len() > 0 && effect(a, b, xs, proposed.keys(), Ok(cs.0@)),
                Err(e) => effect(a, b, xs, proposed.keys(), Err(e)),
            }
        })
}

pub(crate) fn update(
    target: &mut Destination<'_>, active: &mut NodeMap, sites: &[Site], kinds: Vec<NodeKind>,
) -> (result: Answer)
    requires
        consistent(state(old(target).current())), btree_map_wf(&old(target).current().known),
        aligned(state(old(target).current()), *old(active)),
        ordered(sites@), sites.len() == kinds.len(),
        fits(old(target).current().document, amount(kinds@, kinds.len() as int)),
    ensures
        final(target).compound() == old(target).compound(),
        final(target).published() == old(target).published(),
        old(target).compound() ==> final(target).owner() == old(target).owner(),
        rebuilt(old(target).current(), final(target).current(), *old(active), *final(active),
            sites@, kinds@, result),
{
    let ghost view = target.current();
    proof { crate::operation_order::order_laws(); }
    let (edits, ids) = match build(target.view(), sites, kinds) {
        Err((i, e)) => {
            assert(cursor(view, keys(sites@), i as int) == u64::MAX);
            return Err(EditError::Document(e));
        },
        Ok(plan) => plan,
    };
    proof { narrow(view.document, amount(kinds@, kinds.len() as int), budget(edits@, 0)); }
    let result = install(target, active, edits, ids, Ghost(keys(sites@)));
    let ghost observed = result;
    proof {
        if let Ok(cs) = observed {
            let log = match cs { None => None, Some(changes) => Some(changes.0@) };
            conclude(view, state(target.current()), ids, sites@, kinds@, edits@, log);
            order(view, state(target.current()), ids, sites@, kinds@, edits@, log);
        }
    }
    result
}

// Visibility and kind materialization remain inputs. The proof quantifies
// over all kinds supplied by the caller, including restored empty blocks.
#[verifier::prophetic]
pub(crate) open spec fn materialized<G: Fn(Site, bool) -> NodeKind>(
    get: G, sites: Sites, repaired: bool, kinds: Seq<NodeKind>,
) -> bool {
    &&& kinds.len() == sites.len()
    &&& forall|i: int| 0 <= i < sites.len() ==>
        #[trigger] get.ensures((sites[i], repaired), kinds[i])
}

fn collect<G: Fn(Site, bool) -> NodeKind>(
    sites: &[Site], repaired: bool, get: G,
) -> (kinds: Vec<NodeKind>)
    requires forall|s: Site| #[trigger] get.requires((s, repaired)),
    ensures materialized(get, sites@, repaired, kinds@),
{
    let mut out = Vec::new();
    let mut i = 0;
    while i < sites.len()
        invariant
            i <= sites.len(), out.len() == i,
            forall|s: Site| #[trigger] get.requires((s, repaired)),
            forall|j: int| 0 <= j < i ==> #[trigger] get.ensures((sites@[j], repaired), out@[j]),
        decreases sites.len() - i,
    {
        let value = get(sites[i], repaired);
        out.push(value);
        i += 1;
    }
    out
}

// No separate hypotheses about the edit batch, traversal uniqueness,
// parent lookup, retained keys or final coverage are needed here.
fn reconstruct<F: Fn(Site) -> Option<bool>, G: Fn(Site, bool) -> NodeKind>(
    target: &mut Destination<'_>, active: &mut NodeMap, ops: &[Move], accept: F, get: G,
) -> (out: (Vec<Site>, bool, Answer, Ghost<Seq<NodeKind>>))
    requires
        consistent(state(old(target).current())), btree_map_wf(&old(target).current().known),
        aligned(state(old(target).current()), *old(active)),
        forall|s: Site| #[trigger] accept.requires((s,)),
        forall|s: Site, b: bool| #[trigger] get.requires((s, b)),
        forall|sites: Sites, b: bool, kinds: Seq<NodeKind>| generated(ops@, accept, sites, b)
            && #[trigger] materialized(get, sites, b, kinds) ==>
            fits(old(target).current().document, amount(kinds, kinds.len() as int)),
    ensures
        final(target).compound() == old(target).compound(),
        final(target).published() == old(target).published(),
        old(target).compound() ==> final(target).owner() == old(target).owner(),
        ({
            let (sites, repaired, result, kinds) = out;
            &&& generated(ops@, accept, sites@, repaired)
            &&& materialized(get, sites@, repaired, kinds@)
            &&& rebuilt(old(target).current(), final(target).current(), *old(active),
                *final(active), sites@, kinds@, result)
        }),
{
    let (sites, repaired) = replay(ops, accept);
    let kinds = collect(sites.as_slice(), repaired, get);
    let ghost values = kinds@;
    let result = update(target, active, sites.as_slice(), kinds);
    (sites, repaired, result, Ghost(values))
}
}
