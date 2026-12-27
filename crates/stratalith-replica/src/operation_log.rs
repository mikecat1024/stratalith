//! Each replica retains committed operations in its own acceptance order.

use std::collections::BTreeMap;
use std::sync::Arc;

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
pub struct OperationLog<Id, Record> {
    origin: Arc<()>,
    records: Vec<Record>,
    by_id: BTreeMap<Id, usize>,
}

#[derive(Debug, PartialEq, Eq)]
pub enum ApplyOutcome {
    Applied,
    Duplicate,
}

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

impl<Id, Record> Default for OperationLog<Id, Record> {
    fn default() -> Self {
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
    /// use stratalith_replica::operation_log::OperationLog;
    /// let mut log = OperationLog::default();
    /// log.try_record(1, &"opened", |_| Ok::<_, ()>(())).unwrap();
    ///
    /// let head = log.head_revision();
    ///
    /// assert_eq!(log.records_at(&head), Some(&["opened"][..]));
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
    /// use stratalith_replica::operation_log::OperationLog;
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
    /// use stratalith_replica::operation_log::OperationLog;
    /// let mut history = OperationLog::default();
    /// history.try_record(9, &"create", |_| Ok::<_, ()>(())).unwrap();
    /// history.try_record(2, &"archive", |_| Ok::<_, ()>(())).unwrap();
    ///
    /// let events = history.records();
    ///
    /// assert_eq!(events, &["create", "archive"]);
    /// ```
    pub fn records(&self) -> &[Record] {
        &self.records
    }

    /// Looks up a committed record by its original ID.
    ///
    /// ```
    /// use stratalith_replica::operation_log::OperationLog;
    /// let mut history = OperationLog::default();
    /// history.try_record(7, &"created", |_| Ok::<_, ()>(())).unwrap();
    ///
    /// let record = history.get(&7);
    ///
    /// assert_eq!(record, Some(&"created"));
    /// ```
    pub fn get(&self, id: &Id) -> Option<&Record> {
        self.by_id.get(id).map(|&index| &self.records[index])
    }

    /// Applies a new record and appends it on success. The callback sees the
    /// previously committed history, so it can check dependencies. A duplicate
    /// or conflicting ID skips the callback. On callback error the ID remains
    /// available for retry. The caller owns any side effects of the callback.
    ///
    /// ```
    /// use stratalith_replica::operation_log::{OperationLog, RecordError};
    /// let mut history = OperationLog::default();
    ///
    /// let pending = history.try_record(2, &"close", |prior| {
    ///     prior.get(&1).map(|_| ()).ok_or("missing open")
    /// });
    ///
    /// assert_eq!(pending, Err(RecordError::Apply("missing open")));
    /// assert!(history.records().is_empty());
    /// ```
    pub fn try_record<E>(
        &mut self,
        id: Id,
        record: &Record,
        apply: impl FnOnce(&Self) -> Result<(), E>,
    ) -> Result<ApplyOutcome, RecordError<E>>
    where
        Record: Clone + Eq,
    {
        if let Some(existing) = self.get(&id) {
            return if existing == record {
                Ok(ApplyOutcome::Duplicate)
            } else {
                Err(RecordError::ConflictingId)
            };
        }
        apply(self).map_err(RecordError::Apply)?;
        let index = self.records.len();
        self.records.push(record.clone());
        self.by_id.insert(id, index);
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
