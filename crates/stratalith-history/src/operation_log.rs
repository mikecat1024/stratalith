use crate::record_index::Admission;
use std::collections::BTreeMap;
use std::sync::Arc;
#[cfg(verus_keep_ghost)]
use vstd::{
    laws_cmp::{obeys_cmp, obeys_cmp_concrete_eq},
    prelude::*,
    std_specs::{btree::btree_map_wf, cmp::PartialEqSpec},
};

/// Identifies a committed prefix of one live log, including its empty revision.
/// The handle remains valid after the log grows or moves. It is local to the
/// originating instance; synchronized or replayed logs have their own IDs.
#[derive(Clone, Debug)]
pub struct RevisionId {
    origin: Arc<()>,
    length: usize,
}

impl PartialEq for RevisionId {
    fn eq(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.origin, &other.origin) && self.length == other.length
    }
}

impl Eq for RevisionId {}

/// Append-only records with caller-supplied identities. Two replicas can accept
/// the same records in different orders.
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
pub struct OperationLog<Id, Record> {
    origin: Arc<()>,
    records: Vec<Record>,
    by_id: BTreeMap<Id, usize>,
}

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub enum ApplyOutcome {
    Applied,
    Duplicate,
}

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
#[derive(Debug, PartialEq, Eq)]
pub enum RecordError<E> {
    ConflictingId,
    Apply(E),
}

impl<E: std::fmt::Display> std::fmt::Display for RecordError<E> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::ConflictingId => f.write_str("different records have the same ID"),
            Self::Apply(error) => error.fmt(f),
        }
    }
}

impl<E: std::error::Error + 'static> std::error::Error for RecordError<E> {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            Self::ConflictingId => None,
            Self::Apply(error) => Some(error),
        }
    }
}

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
impl<Id, Record> Default for OperationLog<Id, Record> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r.valid(), r.entries() == seq![], r.index() == Map::empty(),
    ))]
    fn default() -> Self {
        Self::empty()
    }
}

#[cfg(verus_keep_ghost)]
verus! {
impl<Id, Record> OperationLog<Id, Record> {
    pub closed spec fn entries(&self) -> Seq<Record> { self.records@ }

    pub closed spec fn index(&self) -> Map<Id, usize> { self.by_id@ }

    pub closed spec fn valid(&self) -> bool {
        &&& btree_map_wf(&self.by_id)
        &&& forall|id: Id| self.by_id@.contains_key(id) ==>
            (#[trigger] self.by_id@[id]) < self.records@.len()
    }
}

impl<Id, Record: Clone> OperationLog<Id, Record> {
    #[verifier::prophetic]
    pub open spec fn appended(&self, next: &Self, id: Id, record: &Record) -> bool {
        &&& !self.index().contains_key(id)
        &&& next.index() == self.index().insert(id, self.entries().len() as usize)
        &&& next.entries() == self.entries().push(next.entries().last())
        &&& cloned(*record, next.entries().last())
    }
}

impl<Id, Record: Clone + Eq> OperationLog<Id, Record> {
    #[verifier::prophetic]
    pub open spec fn transition<E>(&self, next: &Self, id: Id, record: &Record,
        result: Result<ApplyOutcome, RecordError<E>>) -> bool {
        &&& next.valid()
        &&& result != Ok(ApplyOutcome::Applied) ==> *next == *self
        &&& match result {
            Ok(ApplyOutcome::Applied) => self.appended(next, id, record),
            Ok(ApplyOutcome::Duplicate) => self.index().contains_key(id)
                && (Record::obeys_eq_spec() ==> self.entries()[self.index()[id] as int].eq_spec(record)),
            Err(RecordError::ConflictingId) => self.index().contains_key(id)
                && (Record::obeys_eq_spec() ==> !self.entries()[self.index()[id] as int].eq_spec(record)),
            Err(RecordError::Apply(_)) => !self.index().contains_key(id),
        }
    }
}
}

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
impl<Id, Record> OperationLog<Id, Record> {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r.valid(), r.entries() == seq![], r.index() == Map::empty(),
    ))]
    pub(crate) fn empty() -> Self {
        Self {
            origin: Arc::new(()),
            records: Vec::new(),
            by_id: BTreeMap::new(),
        }
    }
}

impl<Id: Ord, Record> OperationLog<Id, Record> {
    /// Captures the current revision. Rejected and duplicate records do not advance it.
    ///
    /// ```
    /// use stratalith_history::OperationLog;
    /// let mut log = OperationLog::default();
    /// let empty = log.head_revision();
    ///
    /// log.try_record(1, &"opened", |_| Ok::<_, ()>(())).unwrap();
    ///
    /// assert_ne!(log.head_revision(), empty);
    /// ```
    pub fn head_revision(&self) -> RevisionId {
        RevisionId {
            origin: self.origin.clone(),
            length: self.records.len(),
        }
    }

    /// Borrows the exact prefix accepted at this revision. A handle from
    /// another log returns `None`, even when both logs contain the same records.
    ///
    /// ```
    /// use stratalith_history::OperationLog;
    /// let mut log = OperationLog::default();
    /// log.try_record(1, &"opened", |_| Ok::<_, ()>(())).unwrap();
    /// let opened = log.head_revision();
    /// log.try_record(2, &"closed", |_| Ok::<_, ()>(())).unwrap();
    ///
    /// let records = log.records_at(&opened).unwrap();
    ///
    /// assert_eq!(records, &["opened"]);
    /// ```
    pub fn records_at(&self, revision: &RevisionId) -> Option<&[Record]> {
        Arc::ptr_eq(&self.origin, &revision.origin).then(|| &self.records[..revision.length])
    }

    /// Returns successfully recorded values in local commit order.
    ///
    /// ```
    /// use stratalith_history::OperationLog;
    /// let mut history = OperationLog::default();
    /// history.try_record(9, &"create", |_| Ok::<_, ()>(())).unwrap();
    /// history.try_record(2, &"archive", |_| Ok::<_, ()>(())).unwrap();
    ///
    /// let events = history.records();
    ///
    /// assert_eq!(events, &["create", "archive"]);
    /// ```
    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r@ == self.entries()))]
    pub fn records(&self) -> &[Record] {
        &self.records
    }

    /// Looks up a committed record by its original ID.
    ///
    /// ```
    /// use stratalith_history::OperationLog;
    /// let mut history = OperationLog::default();
    /// history.try_record(7, &"created", |_| Ok::<_, ()>(())).unwrap();
    ///
    /// let record = history.get(&7);
    ///
    /// assert_eq!(record, Some(&"created"));
    /// ```
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires self.valid(), obeys_cmp::<Id>(), obeys_cmp_concrete_eq::<Id>(),
        ensures r.is_some() == self.index().contains_key(*id),
            r.is_some() ==> *r.unwrap() == self.entries()[self.index()[*id] as int],
    ))]
    pub fn get(&self, id: &Id) -> Option<&Record> {
        crate::record_index::lookup(&self.by_id, &self.records, id)
    }

    /// Applies a new record and appends it on success. The callback sees the
    /// previously committed history, so it can check dependencies. A duplicate
    /// or conflicting ID skips the callback. On callback error the ID remains
    /// available for retry. The caller owns any side effects of the callback.
    ///
    /// ```
    /// use stratalith_history::{OperationLog, RecordError};
    /// let mut history = OperationLog::default();
    ///
    /// let pending = history.try_record(2, &"close", |prior| {
    ///     prior.get(&1).map(|_| ()).ok_or("missing open")
    /// });
    ///
    /// assert_eq!(pending, Err(RecordError::Apply("missing open")));
    /// assert!(history.records().is_empty());
    /// ```
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).valid(), obeys_cmp::<Id>(), obeys_cmp_concrete_eq::<Id>(),
            !old(self).index().contains_key(id) ==> apply.requires((old(self),)),
        ensures old(self).transition(final(self), id, record, r),
            match r {
                Ok(ApplyOutcome::Applied) => apply.ensures((old(self),), Ok(())),
                Err(RecordError::Apply(e)) => apply.ensures((old(self),), Err(e)),
                _ => true,
            },
    ))]
    pub fn try_record<E>(
        &mut self,
        id: Id,
        record: &Record,
        apply: impl FnOnce(&Self) -> Result<(), E>,
    ) -> Result<ApplyOutcome, RecordError<E>>
    where
        Record: Clone + Eq,
    {
        let prior = &*self;
        let attempt = {
            #[cfg_attr(verus_keep_ghost, verus_spec(r =>
                requires apply.requires((prior,)),
                ensures apply.ensures((prior,), r),
            ))]
            || -> Result<(), E> { apply(prior) }
        };
        let decision = crate::record_index::apply_new(self.get(&id), record, attempt);
        self.finish(id, record, decision)
    }

    /// Applies a fresh record to caller-owned state and appends it on success.
    /// Duplicate and conflicting IDs leave the state untouched. A callback
    /// error leaves its changes to the state in place and the ID free for retry.
    ///
    /// ```
    /// use stratalith_history::OperationLog;
    /// let mut history = OperationLog::default();
    /// let mut text = String::new();
    /// for _ in 0..2 {
    ///     history.try_record_with(7, &'a', &mut text, |_, text| {
    ///         text.push('a');
    ///         Ok::<_, ()>(())
    ///     }).unwrap();
    /// }
    /// assert_eq!(text, "a");
    /// ```
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).valid(), obeys_cmp::<Id>(), obeys_cmp_concrete_eq::<Id>(),
            !old(self).index().contains_key(id) ==>
                (forall|s: &mut S| *s == *old(state) ==> #[trigger] apply.requires((old(self), s))),
        ensures old(self).transition(final(self), id, record, r),
            match r {
                Ok(ApplyOutcome::Applied) => exists|s: &mut S| *s == *old(state)
                    && *final(s) == *final(state) && #[trigger] apply.ensures((old(self), s), Ok(())),
                Err(RecordError::Apply(e)) => exists|s: &mut S| *s == *old(state)
                    && *final(s) == *final(state) && #[trigger] apply.ensures((old(self), s), Err(e)),
                _ => *final(state) == *old(state),
            },
    ))]
    pub fn try_record_with<S, E>(
        &mut self,
        id: Id,
        record: &Record,
        state: &mut S,
        apply: impl FnOnce(&Self, &mut S) -> Result<(), E>,
    ) -> Result<ApplyOutcome, RecordError<E>>
    where
        Record: Clone + Eq,
    {
        let decision = crate::record_index::apply_new_with(self.get(&id), record, self, state, apply);
        self.finish(id, record, decision)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires old(self).valid(), obeys_cmp::<Id>(), obeys_cmp_concrete_eq::<Id>(),
            decision is Attempted ==> !old(self).index().contains_key(id),
        ensures final(self).valid(),
            r != Ok(ApplyOutcome::Applied) ==> *final(self) == *old(self),
            match r {
                Ok(ApplyOutcome::Applied) => {
                    &&& decision == Admission::Attempted(Ok(()))
                    &&& old(self).appended(final(self), id, record)
                },
                Ok(ApplyOutcome::Duplicate) => decision == Admission::Duplicate,
                Err(RecordError::ConflictingId) => decision == Admission::Conflict,
                Err(RecordError::Apply(e)) => decision == Admission::Attempted(Err(e)),
            },
    ))]
    fn finish<E>(
        &mut self, id: Id, record: &Record, decision: Admission<E>,
    ) -> Result<ApplyOutcome, RecordError<E>>
    where
        Record: Clone,
    {
        match decision {
            Admission::Duplicate => return Ok(ApplyOutcome::Duplicate),
            Admission::Conflict => return Err(RecordError::ConflictingId),
            Admission::Attempted(Err(error)) => return Err(RecordError::Apply(error)),
            Admission::Attempted(Ok(_unit)) => {
                #[cfg(verus_keep_ghost)]
                proof! { assert(_unit =~= ()); }
            }
        }
        crate::record_index::commit(&mut self.by_id, &mut self.records, id, record.clone());
        Ok(ApplyOutcome::Applied)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn repeated_ids_skip_application_and_preserve_the_original_record() {
        let mut history = OperationLog::default();
        history
            .try_record(7, &"published", |_| Ok::<_, ()>(()))
            .unwrap();
        let base = history.head_revision();

        let replay = history.try_record(7, &"published", |_| Err("unexpected call"));
        let conflict = history.try_record(7, &"archived", |_| Err("unexpected call"));
        let failed = history.try_record(8, &"closed", |_| Err("rejected"));

        assert_eq!(replay, Ok(ApplyOutcome::Duplicate));
        assert_eq!(conflict, Err(RecordError::ConflictingId));
        assert_eq!(failed, Err(RecordError::Apply("rejected")));
        assert_eq!(base, history.head_revision());
        assert_eq!(history.records(), &["published"]);

        let retry = history.try_record(8, &"closed", |prior| {
            assert_eq!(prior.head_revision(), base);
            assert_eq!(prior.get(&8), None);
            Ok::<_, ()>(())
        });
        assert_eq!(retry, Ok(ApplyOutcome::Applied));
        assert_eq!(history.records(), &["published", "closed"]);
        assert_eq!(history.get(&8), Some(&"closed"));
    }

    #[test]
    fn only_fresh_ids_reach_the_state_even_when_application_fails() {
        let mut history = OperationLog::default();
        let mut attempts = Vec::new();
        let mut submit = |id, record, result| {
            history.try_record_with(id, &record, &mut attempts, |prior, attempts| {
                attempts.push((record, prior.records().len()));
                result
            })
        };

        assert_eq!(submit(1, 'a', Ok(())), Ok(ApplyOutcome::Applied));
        assert_eq!(submit(1, 'a', Ok(())), Ok(ApplyOutcome::Duplicate));
        assert_eq!(submit(1, 'b', Ok(())), Err(RecordError::ConflictingId));
        assert_eq!(submit(2, 'c', Err("rejected")), Err(RecordError::Apply("rejected")));
        assert_eq!(submit(2, 'd', Ok(())), Ok(ApplyOutcome::Applied));

        assert_eq!(attempts, [('a', 0), ('c', 1), ('d', 1)]);
        assert_eq!(history.records(), &['a', 'd']);
    }

    #[test]
    fn revisions_are_scoped_to_their_log_even_when_records_match() {
        let mut a = OperationLog::default();
        let mut b = OperationLog::default();
        for log in [&mut a, &mut b] {
            log.try_record(7, &"published", |_| Ok::<_, ()>(()))
                .unwrap();
        }
        let a_head = a.head_revision();

        let foreign = b.records_at(&a_head);

        assert_eq!(foreign, None);
        assert_ne!(b.head_revision(), a_head);
    }
}
