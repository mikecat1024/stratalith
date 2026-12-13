//! Reconstruct the visible tree from committed structural patches. Read
//! the same undo state throughout, including when it hides earlier writes.
use super::{
    DocumentOperation, EditError, NodeId, NodeKind, NodeMap, OperationId, OperationLog, PositionError,
    UndoState, materialize::Kinds, plan, replica_write::Destination,
};
use std::collections::BTreeSet;
#[cfg(not(verus_keep_ghost))]
use super::{admission, scan, structure::Structure, walk::Site};
#[cfg(not(verus_keep_ghost))]
use stratalith_document::ChangeSet;
#[cfg(verus_keep_ghost)]
use crate::{
    availability::{finish, reached}, builtin::CARET_PARAGRAPH, catalog, diff_budget::amount,
    dispatch::ChangeSet, document_log::indexed, numbering::cursor,
    projection_trace::{consistent, state}, propose::Sites, reconstruct::updated,
    replay_layout::{admission, admitted, scan, structure::Structure, walk::{Site, keys, ordered}},
    replica_write::Projection, scan_order::stamps, stream::{Source, materialized, source},
    structural_log, structural_width::fits, unissued::supply, visible_install::aligned,
};
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, std_specs::btree::{btree_map_wf, btree_set_wf}};

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
pub(crate) struct History<'a> {
    pub(crate) log: &'a OperationLog<OperationId, DocumentOperation>,
    pub(crate) groups: &'a UndoState,
    pub(crate) index: &'a BTreeSet<(u64, OperationId)>,
}

#[cfg(verus_keep_ghost)]
verus! {
impl History<'_> {
    pub(crate) open spec fn valid(&self) -> bool {
        self.log.valid() && self.groups.well_formed() && btree_set_wf(self.index)
    }

    pub(crate) open spec fn covered(&self) -> bool {
        scan::covered(self.log, self.index@)
    }

    #[verifier::prophetic]
    pub(crate) open spec fn shown<
        A: Fn(&Structure, Site, &NodeKind) -> bool, F: Fn(OperationId) -> Option<bool>,
    >(&self, allowed: A, live: F, sites: Sites, kinds: Source, flag: bool) -> bool {
        &&& ordered(sites) && sites.len() > 0
        &&& flag ==> sites.last() == (CARET_PARAGRAPH, None)
        &&& forall|i: int| 0 <= i < sites.len() ==>
            source(kinds, flag).contains_key((#[trigger] sites[i]).0)
        &&& exists|s: Structure| {
            &&& s.valid() && s.kinds@ == kinds
            &&& #[trigger] scan::scanned(self.log, self.groups, self.index@, &s)
            &&& admitted::projection(&s, allowed, live, sites, flag)
        }
    }

    #[verifier::prophetic]
    pub(crate) open spec fn outcome<
        A: Fn(&Structure, Site, &NodeKind) -> bool, F: Fn(OperationId) -> Option<bool>,
        G: Fn(OperationId) -> Option<String>,
    >(
        &self, before: Projection, after: Projection, old_ids: NodeMap, ids: NodeMap,
        allowed: A, live: F, read: G, result: Result<Option<ChangeSet>, EditError>,
    ) -> bool {
        &&& indexed(self.log) && structural_log::exact(self.log, self.index@) ==> self.covered()
        &&& if !self.covered() {
            before == after && old_ids == ids
                && result == Err(EditError::Position(PositionError::UnrepresentableDocument))
        } else {
            exists|sites: Sites, kinds: Source, flag: bool| {
                &&& #[trigger] self.shown(allowed, live, sites, kinds, flag)
                &&& updated(before, after, old_ids, ids, sites, source(kinds, flag), read, result)
                &&& result.is_ok() || cursor(before, keys(sites), sites.len() as int) <= u64::MAX ==>
                    reached(before, after, old_ids, ids, sites, kinds, flag, read, result)
            }
        }
    }
}
}

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
impl History<'_> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.valid(),
            forall|s: &Structure, site: Site, k: &NodeKind| #[trigger] allowed.requires((s, site, k)),
            forall|key: OperationId| #[trigger] live.requires((key,)),
        ensures r.is_some() == self.covered(),
            r matches Some((sites, kinds, flag)) ==> btree_map_wf(&kinds)
                && self.shown(*allowed, *live, sites@, kinds@, flag),
    ))]
    pub(super) fn gather<A: Fn(&Structure, Site, &NodeKind) -> bool, F: Fn(OperationId) -> Option<bool>>(
        &self,
        allowed: &A,
        live: &F,
    ) -> Option<(Vec<Site>, Kinds, bool)> {
        let s = scan::replay(self.log, self.groups, self.index)?;
        #[cfg(verus_keep_ghost)]
        proof! {
            let rows = stamps(self.index@);
            let input = scan::events(self.log, self.groups, rows);
            let init = choose|init: catalog::Table| catalog::initial(init)
                && #[trigger] scan::resolved(&s, init, input, rows.len() as int);
            assert(s.represents(catalog::replay(init, input, rows.len() as int)));
        }
        let (sites, flag) = admission::visible(&s, allowed, live);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|i: int| 0 <= i < sites.len() implies
                source(s.kinds@, flag).contains_key((#[trigger] sites@[i]).0) by {
                if flag && i == sites.len()-1 { assert(sites@[i] == sites@.last()); }
            }
            assert(self.shown(*allowed, *live, sites@, s.kinds@, flag));
        }
        Some((sites, s.kinds, flag))
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.valid(),
            consistent(state(old(target).current())), btree_map_wf(&old(target).current().known),
            aligned(state(old(target).current()), *old(active)),
            supply(fresh, old(target).current().document.arena.next_id),
            forall|s: &Structure, site: Site, k: &NodeKind| #[trigger] allowed.requires((s, site, k)),
            forall|key: OperationId| #[trigger] live.requires((key,)),
            forall|key: OperationId| #[trigger] read.requires((key,)),
            forall|sites: Sites, kinds: Source, flag: bool, values: Seq<NodeKind>|
                #[trigger] self.shown(*allowed, *live, sites, kinds, flag)
                && #[trigger] materialized(*read, sites, source(kinds, flag), values) ==>
                fits(old(target).current().document, amount(values, values.len() as int)),
        ensures
            final(target).compound() == old(target).compound(),
            final(target).published() == old(target).published(),
            old(target).compound() ==> final(target).owner() == old(target).owner(),
            self.outcome(old(target).current(), final(target).current(), *old(active), *final(active),
                *allowed, *live, *read, r),
    ))]
    pub(super) fn update<
        I: Iterator<Item = NodeId>,
        A: Fn(&Structure, Site, &NodeKind) -> bool,
        F: Fn(OperationId) -> Option<bool>,
        G: Fn(OperationId) -> Option<String>,
    >(
        &self,
        target: &mut Destination<'_>,
        active: &mut NodeMap,
        fresh: I,
        allowed: &A,
        live: &F,
        read: &G,
    ) -> Result<Option<ChangeSet>, EditError> {
        #[cfg(verus_keep_ghost)]
        proof! {
            if indexed(self.log) && structural_log::exact(self.log, self.index@) {
                structural_log::complete(self.log, self.index@);
            }
        }
        let (sites, kinds, flag) = self.gather(allowed, live)
            .ok_or(EditError::Position(PositionError::UnrepresentableDocument))?;
        let result = plan::update(target, active, &sites, kinds, flag, fresh, read);
        #[cfg(verus_keep_ghost)]
        proof! {
            let view = old(target).current();
            if result.is_ok() || cursor(view, keys(sites@), sites.len() as int) <= u64::MAX {
                finish(view, target.current(), *old(active), *active, sites@, flag, kinds@, *read, result);
            }
        }
        result
    }
}
