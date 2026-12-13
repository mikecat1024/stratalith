//! Reconstruct the visible tree from committed structural patches. Read
//! the same undo state throughout, including when it hides earlier writes.
use super::{
    DocumentOperation, EditError, NodeId, NodeMap, OperationId, OperationLog, PositionError,
    materialize::Kinds, plan, replica_write::Destination, selective::Effects, text_reads,
};
use std::collections::BTreeSet;
#[cfg(not(verus_keep_ghost))]
use super::{admission, scan, walk::Site};
#[cfg(not(verus_keep_ghost))]
use stratalith_document::ChangeSet;
#[cfg(verus_keep_ghost)]
use crate::{
    NodeKind, builtin::CARET_PARAGRAPH, catalog, current_text::{self, current, fetched, reads},
    diff_budget::amount, document_effects, log_activity, removed_text,
    dispatch::ChangeSet, document_log::indexed,
    projection_trace::{consistent, state}, propose::Sites,
    replay_layout::{admission, admitted, scan, structure::Structure, walk::{Site, ordered}},
    replica_write::Projection, scan_order::stamps, stream::{Source, materialized, source},
    structural_log, structural_width::fits, unissued::supply, visible_install::aligned,
};
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, std_specs::btree::{btree_map_wf, btree_set_wf}};

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
pub(crate) struct History<'a> {
    pub(crate) log: &'a OperationLog<OperationId, DocumentOperation>,
    pub(crate) effects: &'a Effects,
    pub(crate) index: &'a BTreeSet<(u64, OperationId)>,
}

#[cfg(verus_keep_ghost)]
verus! {
impl History<'_> {
    pub(crate) open spec fn valid(&self) -> bool {
        self.log.valid() && self.effects.undone.well_formed()
            && text_reads::valid(&self.effects.texts) && btree_set_wf(self.index)
    }

    pub(crate) open spec fn covered(&self) -> bool {
        scan::covered(self.log, self.index@)
    }

    // The delivery proofs speak about the committed log and its effects.
    // Translate that invariant to the weaker lookup contracts used by replay.
    pub(crate) open spec fn linked(&self) -> bool {
        &&& document_effects::ready(self.log, self.effects)
        &&& btree_set_wf(self.index)
        &&& structural_log::exact(self.log, self.index@)
    }

    pub(crate) proof fn inputs(&self)
        requires self.linked(),
        ensures self.valid(), self.covered(),
    {
        text_reads::from_effects(self.log, self.effects);
        structural_log::complete(self.log, self.index@);
    }

    pub(crate) open spec fn displayed(
        &self, s: &Structure, sites: Sites, kinds: Source, flag: bool,
    ) -> bool {
        &&& s.valid() && s.kinds@ == kinds
        &&& scan::scanned(self.log, &self.effects.undone, self.index@, s)
        &&& admitted::projection(s, &self.effects.texts, sites, flag)
        &&& forall|values: Seq<NodeKind>|
            #[trigger] current(&self.effects.texts, sites, source(kinds, flag), values) ==>
                removed_text::nonempty(s.removed.keys(), sites, flag, values)
    }

    pub(crate) open spec fn shown(&self, sites: Sites, kinds: Source, flag: bool) -> bool {
        &&& ordered(sites) && sites.len() > 0
        &&& flag ==> sites.last() == (CARET_PARAGRAPH, None)
        &&& forall|i: int| 0 <= i < sites.len() ==>
            source(kinds, flag).contains_key((#[trigger] sites[i]).0)
        &&& self.linked() ==> log_activity::canonical(self.log, self.index@,
            scan::events(self.log, &self.effects.undone, stamps(self.index@)))
        &&& exists|s: Structure| #[trigger] self.displayed(&s, sites, kinds, flag)
    }

    pub(crate) open spec fn outcome(
        &self, before: Projection, after: Projection, old_ids: NodeMap, ids: NodeMap,
        result: Result<Option<ChangeSet>, EditError>,
    ) -> bool {
        &&& indexed(self.log) && structural_log::exact(self.log, self.index@) ==> self.covered()
        &&& if !self.covered() {
            before == after && old_ids == ids
                && result == Err(EditError::Position(PositionError::UnrepresentableDocument))
        } else {
            exists|sites: Sites, kinds: Source, flag: bool| {
                &&& #[trigger] self.shown(sites, kinds, flag)
                &&& current_text::result(before, after, old_ids, ids, &self.effects.texts, sites,
                    kinds, flag, result)
            }
        }
    }
}
}

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
impl History<'_> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.valid(),
        ensures r.is_some() == self.covered(),
            r matches Some((sites, kinds, flag)) ==> btree_map_wf(&kinds)
                && self.shown(sites@, kinds@, flag),
    ))]
    pub(super) fn gather(&self) -> Option<(Vec<Site>, Kinds, bool)> {
        let s = scan::replay(self.log, &self.effects.undone, self.index)?;
        #[cfg(verus_keep_ghost)]
        proof! {
            if self.linked() {
                log_activity::from_ready(self.log, self.effects, self.index@);
            }
            let rows = stamps(self.index@);
            let input = scan::events(self.log, &self.effects.undone, rows);
            let init = choose|init: catalog::Table| catalog::initial(init)
                && #[trigger] scan::resolved(&s, init, input, rows.len() as int);
            assert(s.represents(catalog::replay(init, input, rows.len() as int)));
        }
        let (sites, flag) = admission::visible(&s, &self.effects.texts);
        #[cfg(verus_keep_ghost)]
        proof! {
            assert forall|i: int| 0 <= i < sites.len() implies
                source(s.kinds@, flag).contains_key((#[trigger] sites@[i]).0) by {
                if flag && i == sites.len()-1 { assert(sites@[i] == sites@.last()); }
            }
            let texts = &self.effects.texts;
            assert forall|values: Seq<NodeKind>|
                #[trigger] current(texts, sites@, source(s.kinds@, flag), values) implies
                removed_text::nonempty(s.removed.keys(), sites@, flag, values) by {
                removed_text::preserved(&s, texts, sites@, flag, values);
            }
            assert(self.displayed(&s, sites@, s.kinds@, flag));
            assert(self.shown(sites@, s.kinds@, flag));
        }
        Some((sites, s.kinds, flag))
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires
            self.valid(),
            consistent(state(old(target).current())), btree_map_wf(&old(target).current().known),
            aligned(state(old(target).current()), *old(active)),
            supply(fresh, old(target).current().document.arena.next_id),
            forall|sites: Sites, kinds: Source, flag: bool, values: Seq<NodeKind>|
                #[trigger] self.shown(sites, kinds, flag)
                && #[trigger] current(&self.effects.texts, sites, source(kinds, flag), values) ==>
                fits(old(target).current().document, amount(values, values.len() as int)),
        ensures
            final(target).compound() == old(target).compound(),
            final(target).published() == old(target).published(),
            old(target).compound() ==> final(target).owner() == old(target).owner(),
            self.outcome(old(target).current(), final(target).current(), *old(active), *final(active),
                r),
    ))]
    pub(super) fn update<I: Iterator<Item = NodeId>>(
        &self,
        target: &mut Destination<'_>,
        active: &mut NodeMap,
        fresh: I,
    ) -> Result<Option<ChangeSet>, EditError> {
        #[cfg(verus_keep_ghost)]
        proof! {
            if indexed(self.log) && structural_log::exact(self.log, self.index@) {
                structural_log::complete(self.log, self.index@);
            }
        }
        let (sites, kinds, flag) = self.gather()
            .ok_or(EditError::Position(PositionError::UnrepresentableDocument))?;
        let texts = &self.effects.texts;
        let read = {
            #[cfg_attr(verus_keep_ghost, verus_spec(r =>
                requires text_reads::valid(texts),
                ensures text_reads::body(texts, key, r),
            ))]
            |key: OperationId| -> Option<String> { text_reads::read(texts, key) }
        };
        #[cfg(verus_keep_ghost)]
        proof! {
            assert(reads(texts, read));
            let src = source(kinds@, flag);
            assert forall|values: Seq<NodeKind>|
                #[trigger] materialized(read, sites@, src, values) implies
                fits(old(target).current().document, amount(values, values.len() as int)) by {
                fetched(texts, read, sites@, src, values);
            }
        }
        let result = plan::update(target, active, &sites, kinds, flag, fresh, &read);
        #[cfg(verus_keep_ghost)]
        proof! {
            current_text::connect(old(target).current(), target.current(), *old(active), *active,
                texts, sites@, kinds@, flag, read, result);
        }
        result
    }
}
