use super::element::{ElementId, ElementSpan};
use super::{ApplyError, ApplyOutcome, OperationId, OperationLog, TextEdit, TextOperation, reindex, state, visible};
#[cfg(verus_keep_ghost)]
use crate::element;
#[cfg(verus_keep_ghost)]
use crate::undo_live::{ready, refreshed, result};
use std::ops::Range;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// Retains the original insertions and individual deletion marks for selective
/// undo. A hidden element continues to anchor other writers' insertions.
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
pub struct TextReplica {
    pub(super) state: state::TextState,
    pub(super) history: OperationLog<OperationId, TextOperation>,
}

#[cfg(verus_keep_ghost)]
verus! {
impl TextReplica {
    pub closed spec fn ready(&self) -> bool {
        ready(&self.history, &self.state)
    }

    pub closed spec fn pristine(&self) -> bool {
        &&& self.ready()
        &&& self.history.entries().len() == 0
        &&& self.history.index() == Map::empty()
        &&& self.state.pristine()
    }

    pub closed spec fn rendered(&self) -> Seq<char> {
        let u = &self.state.union;
        crate::scalar_text::text(u.runs@, u.roots@, &self.state.undone_groups)
    }

    pub closed spec fn visible_ids(&self) -> Seq<ElementId> {
        let u = &self.state.union;
        crate::scalar_index::visible(u.runs@, u.roots@, &self.state.undone_groups)
    }

    pub closed spec fn observed(&self, id: ElementId) -> bool {
        crate::registration::covered(self.state.union.runs@, id)
    }

    pub closed spec fn hidden_at(&self, id: ElementId, offset: usize) -> bool {
        crate::first_view::hidden_at(self, id, offset)
    }
}

pub closed spec fn spans_cover(spans: Seq<ElementSpan>, ids: Seq<ElementId>) -> bool {
    element::valid(spans) && element::expand(spans) == ids
}

pub(crate) proof fn span_contents(spans: Seq<ElementSpan>, ids: Seq<ElementId>)
    requires spans_cover(spans, ids),
    ensures element::valid(spans), element::expand(spans) == ids,
{}

pub(crate) proof fn rendering(replica: &TextReplica)
    requires replica.ready(),
    ensures ({
        let u = &replica.state.union;
        let g = &replica.state.undone_groups;
        &&& replica.rendered() == crate::scalar_text::text(u.runs@, u.roots@, g)
        &&& replica.rendered() == reindex::rendered(u.runs@, u.order@, u.order@.len() as int)
        &&& replica.visible_ids() == crate::scalar_index::visible(u.runs@, u.roots@, g)
        &&& replica.visible_ids().len() == replica.rendered().len() == visible::length(u.order@)
    }),
{
    let u = &replica.state.union;
    let g = &replica.state.undone_groups;
    crate::scalar_index::exact(u.runs@, u.roots@, g);
    crate::scalar_render::exact(u.runs@, u.roots@, g, u.order@);
}

pub(crate) proof fn initial(replica: &TextReplica)
    requires replica.pristine(),
    ensures replica.ready(), ready(&replica.history, &replica.state),
        replica.history.entries().len() == 0, replica.history.index() == Map::empty(),
        replica.state.union.runs@ == Map::empty(), replica.state.union.roots@ == seq![],
        replica.state.union.order@ == seq![],
        crate::tail_walk::parent(replica.state.union.runs@, replica.state.union.roots@) == None,
        crate::scalar_text::text(replica.state.union.runs@, replica.state.union.roots@,
            &replica.state.undone_groups) == seq![],
        forall|id: OperationId| #[trigger] replica.state.undone_groups.latest(id) == None,
{
    state::initial(&replica.state);
    let u = &replica.state.union;
    crate::scalar_render::exact(u.runs@, u.roots@, &replica.state.undone_groups, u.order@);
}

pub(crate) proof fn validity(replica: &TextReplica)
    ensures replica.ready() == ready(&replica.history, &replica.state),
{}

pub closed spec fn outcome(
    before: &TextReplica, after: &TextReplica, id: OperationId, timestamp: u64,
    targets: Seq<OperationId>, undone: bool, r: Result<ApplyOutcome, ApplyError>,
) -> bool {
    exists|ids: Vec<OperationId>| #[trigger] ids@ == targets && result(
        &before.history, &after.history, &before.state, &after.state,
        TextOperation { id, timestamp, edit: TextEdit::SetUndone { targets: ids, undone } }, r)
}

// The public method keeps its representation private. A document replica
// can use this lemma to reason about its per-node log and visible index.
pub(crate) proof fn expose(
    before: &TextReplica, after: &TextReplica, id: OperationId, timestamp: u64,
    targets: Seq<OperationId>, undone: bool, r: Result<ApplyOutcome, ApplyError>,
)
    requires after.ready(), outcome(before, after, id, timestamp, targets, undone, r),
    ensures ready(&after.history, &after.state),
        before.history.index().contains_key(id) ==> *after == *before,
        !before.history.index().contains_key(id) ==> {
            let last = after.history.entries().last();
            &&& r == Ok(ApplyOutcome::Applied)
            &&& after.history.index() == before.history.index().insert(id, before.history.entries().len() as usize)
            &&& after.history.entries() == before.history.entries().push(last)
            &&& last.id == id && last.timestamp == timestamp
            &&& match last.edit {
                TextEdit::SetUndone { targets: ids, undone: flag } => ids@ == targets && flag == undone,
                _ => false,
            }
            &&& refreshed(&before.state, &after.state, last)
        },
{
    let ids = choose|ids: Vec<OperationId>| #[trigger] ids@ == targets && result(
        &before.history, &after.history, &before.state, &after.state,
        TextOperation { id, timestamp, edit: TextEdit::SetUndone { targets: ids, undone } }, r);
    let op = TextOperation { id, timestamp, edit: TextEdit::SetUndone { targets: ids, undone } };
    assert(result(&before.history, &after.history, &before.state, &after.state, op, r));
}
}

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
impl Default for TextReplica {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r.ready(), r.pristine(),
    ))]
    fn default() -> Self {
        let state = state::TextState::default();
        let history = OperationLog::default();
        #[cfg(verus_keep_ghost)]
        proof! {
            state::initial(&state);
            let m = state.union.runs@;
            crate::undo_history::start(history.entries(), &state.undone_groups);
            crate::attachment_rank::empty();
            crate::replica_walk::complete(m, state.union.roots@);
            assert(crate::replica_capacity::bound(m, Set::empty()));
        }
        Self { state, history }
    }
}

impl TextReplica {
    /// Counts visible Unicode scalars in the current revision.
    ///
    /// ```
    /// use stratalith_replica::text::TextReplica;
    /// let replica = TextReplica::default();
    ///
    /// let result = replica.visible_len();
    ///
    /// assert_eq!(result, 0);
    /// ```
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.ready(),
        ensures r == self.rendered().len(), r == self.visible_ids().len(),
    ))]
    pub fn visible_len(&self) -> usize {
        #[cfg(verus_keep_ghost)]
        proof! { rendering(self); }
        visible::total(&self.state.union.order)
    }

    /// Looks up the scalar at a zero-based visible offset. The end has no scalar.
    ///
    /// ```
    /// use stratalith_replica::text::TextReplica;
    /// let replica = TextReplica::default();
    ///
    /// let result = replica.element_at(0);
    ///
    /// assert_eq!(result, None);
    /// ```
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.ready(),
        ensures
            r.is_some() == (offset < self.rendered().len()),
            r.is_some() == (offset < self.visible_ids().len()),
            r.is_some() ==> r.unwrap() == self.visible_ids()[offset as int],
    ))]
    pub fn element_at(&self, offset: usize) -> Option<ElementId> {
        let result = visible::visible_at(&self.state.union.order, offset);
        #[cfg(verus_keep_ghost)]
        proof! {
            rendering(self);
            if let Some(id) = result {
                crate::first_view::lookup(self, offset as int, id);
            }
        }
        result
    }

    /// A visible scalar occupies one offset. A hidden scalar occupies an
    /// empty range at its current position. An unknown ID returns `None`.
    ///
    /// ```
    /// use stratalith_replica::text::{ElementId, OperationId, TextOperation, TextReplica};
    /// let mut text = TextReplica::default();
    /// let id = OperationId { writer: [1; 16], sequence: 1, operation: 0 };
    ///
    /// let unknown = text.visible_range_of(ElementId { insertion: id, character: 0 });
    /// text.apply(&TextOperation { id, timestamp: 1,
    ///     edit: text.prepare_replace(0..0, "猫🌱".into()).unwrap() }).unwrap();
    /// let plant = text.element_at(1).unwrap();
    /// let visible = text.visible_range_of(plant);
    /// text.apply(&TextOperation { id: OperationId { sequence: 2, ..id }, timestamp: 2,
    ///     edit: text.prepare_replace(1..2, String::new()).unwrap() }).unwrap();
    /// let deleted = text.visible_range_of(plant);
    ///
    /// assert_eq!(unknown, None);
    /// assert_eq!(visible, Some(1..2));
    /// assert_eq!(deleted, Some(1..1));
    /// ```
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.ready(),
        ensures
            r.is_some() == self.observed(id),
            forall|i: int| 0 <= i < self.visible_ids().len() && #[trigger] self.visible_ids()[i] == id
                ==> r.is_some() && r.unwrap().start == i && r.unwrap().end == i + 1,
            r matches Some(range) ==> {
                let xs = self.visible_ids();
                &&& range.start <= range.end <= xs.len()
                &&& if xs.contains(id) {
                    range.end == range.start + 1 && xs[range.start as int] == id
                } else {
                    range.start == range.end && self.hidden_at(id, range.start)
                }
            },
    ))]
    pub fn visible_range_of(&self, id: ElementId) -> Option<Range<usize>> {
        let u = &self.state.union;
        #[cfg(verus_keep_ghost)]
        proof! { crate::anchor_visible::valid(u.runs@, u.roots@, &self.state.undone_groups, u.order@); }
        let result = super::range_lookup::find(&u.runs, &u.order, id);
        #[cfg(verus_keep_ghost)]
        proof! { crate::first_view::range(self, id, result); }
        result
    }

    /// Groups the visible scalars in a half-open range into insertion spans
    /// in document order. Reversed or out-of-bounds ranges return `None`.
    ///
    /// ```
    /// use stratalith_replica::text::TextReplica;
    /// let text = TextReplica::default();
    /// for (range, expected) in [(0..0, Some(vec![])), (0..1, None)] {
    ///
    ///     let spans = text.element_spans(range);
    ///
    ///     assert_eq!(spans, expected);
    /// }
    /// ```
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.ready(),
        ensures
            r.is_some() == (range.start <= range.end <= self.rendered().len()),
            r.is_some() == (range.start <= range.end <= self.visible_ids().len()),
            r matches Some(spans) ==> {
                &&& spans_cover(spans@, self.visible_ids().subrange(range.start as int, range.end as int))
                &&& (spans@.len() == 0) == (range.start == range.end)
            },
    ))]
    pub fn element_spans(&self, range: Range<usize>) -> Option<Vec<ElementSpan>> {
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost bounds = (range.start as int, range.end as int); }
        let result = visible::head_spans(&self.state.union.order, range);
        #[cfg(verus_keep_ghost)]
        proof! {
            rendering(self);
            if let Some(spans) = &result {
                crate::first_view::spans(self, bounds.0, bounds.1, spans@);
            }
        }
        result
    }

    /// Returns the visible text at the current revision.
    ///
    /// ```
    /// use stratalith_replica::text::TextReplica;
    /// let replica = TextReplica::default();
    ///
    /// let visible = replica.text();
    ///
    /// assert_eq!(visible, "");
    /// ```
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.ready(),
        ensures r@ == self.rendered(),
    ))]
    pub fn text(&self) -> String {
        let u = &self.state.union;
        #[cfg(verus_keep_ghost)]
        proof! {
            rendering(self);
            crate::tail_index::entries(u.runs@, u.roots@, &self.state.undone_groups, u.order@);
        }
        reindex::head_text(&u.runs, &u.order)
    }

    /// Resolves a half-open range of currently visible Unicode scalars.
    /// Returns `None` for a reversed or out-of-bounds range.
    ///
    /// ```
    /// use stratalith_replica::text::{TextReplica, TextEdit};
    /// let replica = TextReplica::default();
    ///
    /// let edit = replica.prepare_replace(0..0, "hello".into()).unwrap();
    ///
    /// assert!(matches!(edit, TextEdit::Replace { deletes, .. } if deletes.is_empty()));
    /// ```
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.ready(),
        ensures
            r.is_some() == (range.start <= range.end <= self.rendered().len()),
            r.is_some() ==> (r matches Some(TextEdit::Replace { insert_after, deletes, text: s }) && {
                let ids = self.visible_ids();
                &&& s@ == text@
                &&& insert_after == if range.start == 0 { None } else { Some(ids[range.start - 1]) }
                &&& spans_cover(deletes@, ids.subrange(range.start as int, range.end as int))
                &&& (deletes@.len() == 0) == (range.start == range.end)
            }),
            self.pristine() && range.start == 0 && range.end == 0 ==>
                (r matches Some(TextEdit::Replace { insert_after: None, deletes, text: s })
                && deletes@.len() == 0 && s@ == text@),
    ))]
    pub fn prepare_replace(&self, range: Range<usize>, text: String) -> Option<TextEdit> {
        #[cfg(verus_keep_ghost)]
        proof_decl! { let ghost bounds = (range.start as int, range.end as int); }
        let result = visible::head_replace(&self.state.union.order, range, text);
        #[cfg(verus_keep_ghost)]
        proof! {
            rendering(self);
            if let Some(TextEdit::Replace { insert_after, deletes, .. }) = &result {
                if let Some(id) = insert_after {
                    crate::first_view::lookup(self, bounds.0 - 1, *id);
                }
                crate::first_view::spans(self, bounds.0, bounds.1, deletes@);
            }
        }
        result
    }

    /// Applies a selective undo or redo to the specified operations.
    /// Delivering the same update again leaves the replica unchanged.
    ///
    /// ```
    /// use stratalith_history::ApplyOutcome;
    /// use stratalith_replica::text::{OperationId, TextOperation, TextReplica};
    /// let mut replica = TextReplica::default();
    /// let target = OperationId { writer: [1; 16], sequence: 1, operation: 0 };
    /// let edit = replica.prepare_replace(0..0, "猫".into()).unwrap();
    /// replica.apply(&TextOperation { id: target, timestamp: 1, edit })?;
    /// let undo = OperationId { sequence: 2, ..target };
    /// assert_eq!(replica.set_undone(undo, 2, &[target], true)?, ApplyOutcome::Applied);
    /// assert_eq!(replica.text(), "");
    /// assert_eq!(replica.set_undone(undo, 2, &[target], true)?, ApplyOutcome::Duplicate);
    /// let redo = OperationId { sequence: 3, ..target };
    /// replica.set_undone(redo, 3, &[target], false)?;
    /// assert_eq!(replica.text(), "猫");
    /// # Ok::<(), stratalith_replica::text::ApplyError>(())
    /// ```
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).ready(),
        ensures final(self).ready(), outcome(old(self), final(self), id, timestamp, targets@, undone, r),
    ))]
    pub fn set_undone(
        &mut self,
        id: OperationId,
        timestamp: u64,
        targets: &[OperationId],
        undone: bool,
    ) -> Result<ApplyOutcome, ApplyError> {
        let mut ids = Vec::with_capacity(targets.len());
        ids.extend_from_slice(targets);
        #[cfg(verus_keep_ghost)]
        proof! { assert(ids@ =~= targets@); }
        let op = TextOperation {
            id,
            timestamp,
            edit: TextEdit::SetUndone { targets: ids, undone },
        };
        state::apply_undo(&mut self.history, &mut self.state, &op)
    }
}
