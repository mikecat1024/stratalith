//! Turn a parent-first traversal into one structural update. Consume
//! each recorded kind once, before assigning that node a local ID.
use super::{
    Edit, EditError, NodeId, NodeMap, OperationId, PositionError, diff::Diff,
    materialize::{self, Kinds}, rebind, replica_write::{Destination, Projection},
};
#[cfg(not(verus_keep_ghost))]
use super::walk::Site;
#[cfg(not(verus_keep_ghost))]
use stratalith_document::ChangeSet;
#[cfg(verus_keep_ghost)]
use crate::{
    NodeKind, availability::{complete, incomplete, ready}, diff_budget::amount, dispatch::ChangeSet,
    numbering::{bound, cursor, prefix, resolve_parent},
    projection_trace::{consistent, prepare_effect, state},
    propose::{self, bounded, history, parent, prepared}, reconstruct::{record, updated},
    replay_layout::walk::{Site, keys, ordered},
    stream::{advance, consumed, materialized, planned, reject, source, stopped},
    structural_width::{budget, fits, narrow}, unissued::supply, visible_install::aligned,
};
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, std_specs::btree::btree_map_wf};

#[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
#[cfg_attr(verus_keep_ghost, verifier::rlimit(20))]
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        view.can_lookup(), consistent(state(*view)), ordered(sites@), btree_map_wf(&kinds),
        supply(fresh, view.document.arena.next_id),
        forall|k: OperationId| #[trigger] read.requires((k,)),
    ensures r.is_ok() == ready(*view, sites@, source(kinds@, repaired)),
    match r {
        Ok((edits, ids)) => planned(*view, sites@, source(kinds@, repaired), *read, edits@, ids),
        Err(e) => stopped(*view, sites@, source(kinds@, repaired), e),
    },
))]
pub(super) fn build<I: Iterator<Item = NodeId>, F: Fn(OperationId) -> Option<String>>(
    view: &Projection,
    sites: &[Site],
    kinds: Kinds,
    repaired: bool,
    mut fresh: I,
    read: &F,
) -> Result<(Vec<Edit>, NodeMap), EditError> {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost src = source(kinds@, repaired);
        let ghost ks = keys(sites@);
    }
    let mut remaining = kinds;
    if repaired {
        materialize::repair(&mut remaining);
    }
    let mut ids = NodeMap::default();
    let mut diff = Diff::new(view);
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost mut values: Seq<NodeKind> = seq![];
        let ghost mut h = seq![diff];
    }
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant
            i <= sites.len(), view.can_lookup(), consistent(state(*view)), ordered(sites@),
            ks == keys(sites@), prefix(*view, ks, i as int, ids),
            supply(fresh, cursor(*view, ks, i as int) as u64),
            src == source(kinds@, repaired), btree_map_wf(&remaining),
            forall|k: OperationId| #[trigger] read.requires((k,)),
            consumed(*read, sites@, src, remaining@, values, i as int),
            history(*view, sites@, values, h, i as int), diff == h.last(),
            diff.valid(view.document), bounded(diff, values, i as int),
        decreases sites.len() - i,
    ))]
    while i < sites.len() {
        let (key, parent_key) = sites[i];
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost rest = remaining@; }
        let Some(kind) = materialize::next_kind(&mut remaining, key, read) else {
            let e = EditError::Position(PositionError::UnrepresentableDocument);
            #[cfg(verus_keep_ghost)]
            proof! {
                reject(*view, sites@, src, rest, *read, values, i as int, ids, e);
                incomplete(*view, sites@, src, e);
            }
            return Err(e);
        };
        #[cfg(verus_keep_ghost)]
        proof! { resolve_parent(*view, ks, sites@, i as int, i as int, ids); }
        let p = match rebind::parent_id(&ids, parent_key) {
            Ok(p) => p,
            Err(e) => return Err(EditError::Position(e)),
        };
        #[cfg(verus_keep_ghost)]
        proof_decl! {
            let ghost before = ids;
            let ghost initial = fresh;
            assert(p == parent(*view, sites@, i as int));
        }
        let assigned = rebind::bind_visible(view, &mut ids, key, &mut fresh);
        #[cfg(verus_keep_ghost)]
        proof! { bound(*view, before, ids, key, initial, fresh, ks, i as int, assigned); }
        let id = match assigned {
            Ok(id) => id,
            Err(error) => {
                let e = EditError::Document(error);
                #[cfg(verus_keep_ghost)]
                proof! {
                    reject(*view, sites@, src, rest, *read, values, i as int, ids, e);
                    incomplete(*view, sites@, src, e);
                }
                return Err(e);
            }
        };
        #[cfg(verus_keep_ghost)]
        proof! { assert(diff.at(p).0 <= i); }
        if let Err(e) = diff.visit(view, id, p, kind) {
            return Err(EditError::Position(e));
        }
        #[cfg(verus_keep_ghost)]
        proof! {
            advance(*read, sites@, src, rest, values, i as int, kind);
            propose::step(*view, sites@, values, h, i as int, diff, kind);
            values = values.push(kind);
            h = h.push(diff);
        }
        i += 1;
    }
    let edits = diff.finish(view);
    #[cfg(verus_keep_ghost)]
    proof! {
        propose::finish(*view, sites@, values, h, edits@, ids);
        assert(materialized(*read, sites@, src, values));
        complete(*view, sites@, src, *read, values);
    }
    Ok((edits, ids))
}

// The proposed ID map becomes visible only if the document accepts
// the generated edits. A failure during planning never calls install.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires
        consistent(state(old(target).current())), btree_map_wf(&old(target).current().known),
        aligned(state(old(target).current()), *old(active)), ordered(sites@), btree_map_wf(&kinds),
        supply(fresh, old(target).current().document.arena.next_id),
        forall|k: OperationId| #[trigger] read.requires((k,)),
        forall|values: Seq<NodeKind>|
            #[trigger] materialized(*read, sites@, source(kinds@, repaired), values) ==>
                fits(old(target).current().document, amount(values, values.len() as int)),
    ensures
        final(target).compound() == old(target).compound(),
        final(target).published() == old(target).published(),
        old(target).compound() ==> final(target).owner() == old(target).owner(),
        updated(old(target).current(), final(target).current(), *old(active), *final(active),
            sites@, source(kinds@, repaired), *read, r),
))]
pub(super) fn update<I: Iterator<Item = NodeId>, F: Fn(OperationId) -> Option<String>>(
    target: &mut Destination<'_>,
    active: &mut NodeMap,
    sites: &[Site],
    kinds: Kinds,
    repaired: bool,
    fresh: I,
    read: &F,
) -> Result<Option<ChangeSet>, EditError> {
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost view = target.current();
        let ghost src = source(kinds@, repaired);
        crate::operation_order::order_laws();
    }
    let (edits, ids) = build(target.view(), sites, kinds, repaired, fresh, read)?;
    #[cfg(verus_keep_ghost)]
    proof_decl! {
        let ghost values = choose|vs: Seq<NodeKind>| {
            &&& #[trigger] materialized(*read, sites@, src, vs)
            &&& prepared(view, sites@, vs, edits@)
            &&& budget(edits@, 0) <= amount(vs, vs.len() as int)
        };
        narrow(view.document, amount(values, values.len() as int), budget(edits@, 0));
        prepare_effect(view, edits@, ids.keys(), 0);
    }
    let result = target.install(active, edits, ids);
    #[cfg(verus_keep_ghost)]
    proof! {
        record(view, target.current(), *old(active), *active, sites@, values, edits@, ids, result);
        assert(updated(view, target.current(), *old(active), *active, sites@, src, *read, result));
    }
    result
}
