#[cfg(test)]
use crate::history::History;
use crate::history::{DeltaRequest, Ranges, SyncState, UploadQueue};
use std::collections::BTreeMap;

use deltalith_store::index::{RowIndex, RowSpan};

struct Source<R> {
    len: fn(&R) -> usize,
    read: fn(&R, usize) -> Option<Vec<u8>>,
}
use crate::{Delta, DeltaId, Message, TargetId};

/// A missing dependency must leave the replica unchanged so the same bytes
/// can be retried. Permanent errors and duplicates are never queued.
pub enum Apply {
    Applied,
    /// A duplicate or an older write already subsumed by the replica.
    Unchanged,
    MissingDependency,
}

/// Includes previously deferred deltas resolved by this change. A rejected
/// delta does not prevent other ready deltas from being applied.
#[must_use]
pub struct ReceiveReport<E> {
    pub applied: usize,
    pub rejected: Vec<E>,
}

impl<E> ReceiveReport<E> {
    fn empty() -> Self {
        Self {
            applied: 0,
            rejected: Vec::new(),
        }
    }

    fn record(&mut self, outcome: Result<Apply, E>) -> Option<Apply> {
        match outcome {
            Ok(Apply::Applied) => {
                self.applied += 1;
                Some(Apply::Applied)
            }
            Ok(other) => Some(other),
            Err(error) => {
                self.rejected.push(error);
                None
            }
        }
    }
}

#[must_use]
pub struct LocalChanges<E> {
    pub outgoing: Vec<Delta>,
    pub received: ReceiveReport<E>,
}

#[derive(Debug, Eq, PartialEq)]
pub enum SyncError {
    WrongTarget,
    ConflictingId,
    HistoryUnavailable,
    UnexpectedSubscribe,
}

impl std::fmt::Display for SyncError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(match self {
            Self::WrongTarget => "message belongs to another sync target",
            Self::ConflictingId => "delta conflicts with its writer's history",
            Self::HistoryUnavailable => "requested history is unavailable",
            Self::UnexpectedSubscribe => "a client cannot accept a subscription request",
        })
    }
}

impl std::error::Error for SyncError {}

pub enum RelayReply<E> {
    Received(ReceiveReport<E>),
    Subscribed(Vec<Delta>),
    Persisted,
}

pub struct LogEntry {
    pub writer: [u8; 16],
    pub payload: Vec<u8>,
}

/// A target's replica, delta history and causal backlog survive connection changes.
pub struct Session<R, E> {
    /// Edit through the replica's ordinary API, then publish the committed payloads.
    pub replica: R,
    target: TargetId,
    writer: [u8; 16],
    next_sequence: u64,
    apply: fn(&mut R, &[u8]) -> Result<Apply, E>,
    history: BTreeMap<DeltaId, Vec<u8>>,
    archive: RowIndex,
    source: Option<Source<R>>,
    pending: Vec<DeltaId>,
}

impl<R, E> Session<R, E> {
    /// Handle one relay message on the same session across reconnects. Send the
    /// deltas in a subscription reply back to the relay.
    ///
    /// ```
    /// use deltalith_protocol::{Apply, Relay, RelayReply, Session, TargetId};
    /// let mut session = Session::new(TargetId([1; 16]), [2; 16], (), |_, _| Ok::<_, ()>(Apply::Applied));
    /// let mut relay = Relay::default();
    /// let reply = relay.route(1, &(), session.subscribe())?.pop().unwrap();
    ///
    /// let event = session.receive_message(reply.message)?;
    ///
    /// assert!(matches!(event, RelayReply::Subscribed(upload) if upload.is_empty()));
    /// # Ok::<(), Box<dyn std::error::Error>>(())
    /// ```
    pub fn receive_message(&mut self, message: Message) -> Result<RelayReply<E>, SyncError> {
        match message {
            Message::Delta(delta) => self.receive(delta).map(RelayReply::Received),
            Message::Subscribed(request) => self.backfill(&request).map(RelayReply::Subscribed),
            Message::Persisted { target, .. } if target == self.target => Ok(RelayReply::Persisted),
            Message::Persisted { .. } => Err(SyncError::WrongTarget),
            Message::Subscribe(_) => Err(SyncError::UnexpectedSubscribe),
        }
    }

    /// Allocate a unique writer for each new history of this target. Reuse the
    /// session (including its writer and counters) when replacing a connection.
    ///
    /// ```
    /// # mod app { include!(concat!(env!("CARGO_MANIFEST_DIR"), "/examples/support/register.rs")); }
    /// use deltalith_protocol::{Session, TargetId};
    /// let target = TargetId([1; 16]);
    /// let register = app::Register::new(1);
    ///
    /// let session = Session::new(target, [1; 16], register, app::Register::apply);
    ///
    /// assert_eq!(session.replica.value(), 0);
    /// ```
    pub fn new(
        target: TargetId,
        writer: [u8; 16],
        replica: R,
        apply: fn(&mut R, &[u8]) -> Result<Apply, E>,
    ) -> Self {
        Self {
            replica,
            target,
            writer,
            next_sequence: 0,
            apply,
            history: BTreeMap::new(),
            archive: RowIndex::default(),
            source: None,
            pending: Vec::new(),
        }
    }

    /// Index a replica's append-only archive before publishing. Supply the
    /// writer runs in commit order. Each applied delta appends exactly one record.
    /// Subscription needs only IDs. Read payloads on retry or backfill.
    ///
    /// ```
    /// use deltalith_protocol::{Apply,Message,Session,TargetId};
    /// let session=Session::new(TargetId([0;16]),[1;16],vec![42u8],|_,_|Ok::<_,()>(Apply::Unchanged));
    ///
    /// let indexed=session.with_archive([deltalith_store::index::RowSpan {first: deltalith_store::DeltaId {writer: [2;16],sequence: 1}, row: 0, len: 1}],Vec::len,|rows,i|rows.get(i).map(|v|vec![*v]));
    ///
    /// assert!(matches!(indexed.subscribe(),Message::Subscribe(_)));
    /// ```
    pub fn with_archive(
        mut self,
        runs: impl IntoIterator<Item = RowSpan>,
        len: fn(&R) -> usize,
        read: fn(&R, usize) -> Option<Vec<u8>>,
    ) -> Self {
        assert!(self.history.is_empty() && self.source.is_none());
        let mut counts = BTreeMap::new();
        let mut total = 0;
        for run in runs {
            assert_eq!(run.row, total);
            let writer = run.first.writer;
            let sequence = counts.entry(writer).or_insert(0);
            // Transport sequence numbers count committed records per writer.
            // Lamport timestamps may jump when that writer observes another peer.
            let first = DeltaId {
                writer,
                sequence: *sequence,
            };
            assert!(self.archive.insert(RowSpan { first, ..run }));
            *sequence += run.len as u64;
            total += run.len;
        }
        assert_eq!(total, len(&self.replica));
        self.next_sequence = counts.get(&self.writer).copied().unwrap_or(0);
        self.source = Some(Source { len, read });
        self
    }

    fn load(&self, id: DeltaId) -> Option<Vec<u8>> {
        if let Some(bytes) = self.history.get(&id) {
            return Some(bytes.clone());
        }
        (self.source.as_ref()?.read)(&self.replica, self.archive.get(id)?)
    }

    /// Bind a local history to its destination before the first subscription.
    /// This publishes the entire retained history to that target on request.
    ///
    /// ```
    /// use deltalith_protocol::{Apply, Message, Session, TargetId};
    /// let mut session = Session::new(TargetId([0; 16]), [1; 16], (), |_, _| Ok::<_, ()>(Apply::Applied));
    /// let target = TargetId([2; 16]);
    ///
    /// session.bind_target(target);
    ///
    /// assert!(matches!(session.subscribe(), Message::Subscribe(state) if state.target == target));
    /// ```
    pub fn bind_target(&mut self, target: TargetId) {
        self.target = target;
    }

    /// Retain the next committed operation from an ordered source, e.g. a local
    /// journal. Supply each operation once in causal order, starting at zero for
    /// each writer. With an archive, append the operation to the replica
    /// immediately before this call. Use receive for out-of-order deliveries.
    ///
    /// ```
    /// use deltalith_protocol::{Apply, LogEntry, Session, TargetId};
    /// let writer = [1; 16];
    /// let mut session = Session::new(TargetId([0; 16]), writer, (), |_, _| Ok::<_, ()>(Apply::Applied));
    ///
    /// let retained = session.retain_applied(LogEntry { writer, payload: vec![1] });
    ///
    /// assert_eq!(retained.id.sequence, 0);
    /// assert_eq!(session.publish([vec![2]]).outgoing[0].id.sequence, 1);
    /// ```
    pub fn retain_applied(&mut self, entry: LogEntry) -> Delta {
        let row = self.source.as_ref().map(|s| (s.len)(&self.replica) - 1);
        self.retain(entry, row)
    }

    fn retain(&mut self, entry: LogEntry, index: Option<usize>) -> Delta {
        let LogEntry { writer, payload } = entry;
        let sequence = if writer == self.writer {
            let sequence = self.next_sequence;
            self.next_sequence += 1;
            sequence
        } else {
            let first = DeltaId {
                writer,
                sequence: 0,
            };
            let last = DeltaId {
                writer,
                sequence: u64::MAX,
            };
            self.history
                .range(first..=last)
                .next_back()
                .map(|(id, _)| id.sequence)
                .max(self.archive.last(writer))
                .map_or(0, |last| last + 1)
        };
        let id = DeltaId { writer, sequence };
        if let Some(row) = index {
            assert!(self.archive.insert(RowSpan {
                first: id,
                row,
                len: 1
            }));
        } else {
            self.history.insert(id, payload.clone());
        }
        Delta {
            target: self.target,
            id,
            payload,
        }
    }

    /// Advertises retained deltas, including queued deliveries. Send a fresh
    /// subscription on each connection, followed by any newly published deltas.
    ///
    /// ```
    /// use deltalith_protocol::{Apply, Message, Session, TargetId};
    /// let session = Session::new(TargetId([0; 16]), [1; 16], (), |_, _| Ok::<_, ()>(Apply::Applied));
    ///
    /// let subscription = session.subscribe();
    ///
    /// assert!(matches!(subscription, Message::Subscribe(_)));
    /// ```
    pub fn subscribe(&self) -> Message {
        Message::Subscribe(SyncState {
            target: self.target,
            ranges: Ranges::of(&self.history, &self.archive),
        })
    }

    /// Returns every requested delta or an error before any are sent. When
    /// history is unavailable, recover it from another replica or establish a
    /// new shared baseline under a fresh target.
    ///
    /// ```
    /// use deltalith_protocol::{Apply, Message, Relay, Session, TargetId};
    /// let mut session = Session::new(TargetId([1; 16]), [2; 16], (), |_, _| Ok::<_, ()>(Apply::Applied));
    /// let changes = session.publish([vec![42]]);
    /// let mut relay = Relay::default();
    /// let replies = relay.route(1, &(), session.subscribe())?;
    /// let Message::Subscribed(request) = &replies.last().unwrap().message else { unreachable!() };
    ///
    /// let upload = session.backfill(request)?;
    ///
    /// assert_eq!(upload, changes.outgoing);
    /// # Ok::<(), Box<dyn std::error::Error>>(())
    /// ```
    pub fn backfill(&self, request: &DeltaRequest) -> Result<Vec<Delta>, SyncError> {
        if request.target != self.target {
            return Err(SyncError::WrongTarget);
        }
        request
            .ranges
            .payloads(self.target, |id| self.load(id))
            .ok_or(SyncError::HistoryUnavailable)
    }

    /// Read up to 256 contiguous missing deltas or 1 MiB per call. A larger
    /// delta travels alone. Failure keeps the request intact for retry.
    /// An empty result means that the request has been consumed.
    ///
    /// ```
    /// use deltalith_protocol::{Session,Apply,Message,Relay,TargetId};
    /// let mut session=Session::new(TargetId([1;16]),[2;16],(),|_,_|Ok::<_,()>(Apply::Applied));
    /// let _=session.publish(vec![vec![7];300]);
    /// let mut relay=Relay::default();
    /// let response=relay.route(1,&(),session.subscribe())?.pop().unwrap();
    /// let Message::Subscribed(mut request)=response.message else{unreachable!()};
    ///
    /// let first=session.backfill_page(&mut request)?;
    /// let last=session.backfill_page(&mut request)?;
    ///
    /// assert_eq!(first.len(),256);
    /// assert_eq!(last.len(),44);
    /// # Ok::<(),Box<dyn std::error::Error>>(())
    /// ```
    pub fn backfill_page(&self, request: &mut DeltaRequest) -> Result<Vec<Delta>, SyncError> {
        if request.target != self.target {
            return Err(SyncError::WrongTarget);
        }
        request
            .ranges
            .take_page(self.target, |id| self.load(id))
            .ok_or(SyncError::HistoryUnavailable)
    }

    /// Read the next contiguous page when the transport is writable. Only
    /// ID ranges remain queued while the transport is blocked.
    ///
    /// ```
    /// use deltalith_protocol::{Apply, Session, TargetId, UploadQueue};
    /// let mut session = Session::new(TargetId([1; 16]), [2; 16], (), |_, _| Ok::<_, ()>(Apply::Applied));
    /// let mut queue = UploadQueue::default();
    /// let changes = session.publish(vec![vec![7]; 300]);
    /// queue.extend(changes.outgoing.iter().map(|delta| delta.id));
    ///
    /// let page = session.upload_page(&mut queue)?;
    ///
    /// assert_eq!(page, changes.outgoing[..256]);
    /// assert_eq!(session.upload_page(&mut queue)?, changes.outgoing[256..]);
    /// assert!(session.upload_page(&mut queue)?.is_empty());
    /// # Ok::<(), deltalith_protocol::SyncError>(())
    /// ```
    pub fn upload_page(&self, queue: &mut UploadQueue) -> Result<Vec<Delta>, SyncError> {
        queue
            .ranges
            .take_page(self.target, |id| self.load(id))
            .ok_or(SyncError::HistoryUnavailable)
    }

    /// Retains committed operations even when no transport is available. A
    /// local commit can also satisfy a pending incoming dependency.
    ///
    /// ```
    /// # mod app { include!(concat!(env!("CARGO_MANIFEST_DIR"), "/examples/support/register.rs")); }
    /// use deltalith_protocol::{Session, TargetId};
    /// let target = TargetId([1; 16]);
    /// let mut session = Session::new(target, [1; 16], app::Register::new(1), app::Register::apply);
    /// let write = session.replica.write(42)?;
    ///
    /// let changes = session.publish([write]);
    ///
    /// assert_eq!(changes.outgoing[0].target, target);
    /// assert_eq!(session.replica.value(), 42);
    /// assert!(changes.received.rejected.is_empty());
    /// # Ok::<(), &'static str>(())
    /// ```
    pub fn publish(&mut self, committed: impl IntoIterator<Item = Vec<u8>>) -> LocalChanges<E> {
        let committed = committed.into_iter().collect::<Vec<_>>();
        let start = self
            .source
            .as_ref()
            .and_then(|s| (s.len)(&self.replica).checked_sub(committed.len()));
        let outgoing: Vec<_> = committed
            .into_iter()
            .enumerate()
            .map(|(i, payload)| {
                self.retain(
                    LogEntry {
                        writer: self.writer,
                        payload,
                    },
                    start.map(|n| n + i),
                )
            })
            .collect();
        let mut received = ReceiveReport::empty();
        if !outgoing.is_empty() {
            self.retry(&mut received);
        }
        LocalChanges { outgoing, received }
    }

    /// Live and replayed deltas use the same application and dependency queue.
    /// A permanent rejection leaves the delta out of the advertised history.
    ///
    /// ```
    /// # mod app { include!(concat!(env!("CARGO_MANIFEST_DIR"), "/examples/support/register.rs")); }
    /// use deltalith_protocol::{Delta, DeltaId, Session, TargetId};
    /// let target = TargetId([1; 16]);
    /// let mut alice = app::Register::new(1);
    /// let mut session = Session::new(target, [2; 16], app::Register::new(2), app::Register::apply);
    /// let id = DeltaId { writer: [1; 16], sequence: 0 };
    /// let delta = Delta { target, id, payload: alice.write(42)? };
    ///
    /// let report = session.receive(delta)?;
    ///
    /// assert_eq!(report.applied, 1);
    /// assert!(report.rejected.is_empty());
    /// assert_eq!(session.replica.value(), 42);
    /// # Ok::<(), Box<dyn std::error::Error>>(())
    /// ```
    pub fn receive(&mut self, delta: Delta) -> Result<ReceiveReport<E>, SyncError> {
        let mut report = ReceiveReport::empty();
        if !self.is_new(&delta)? {
            return Ok(report);
        }
        match report.record((self.apply)(&mut self.replica, &delta.payload)) {
            Some(Apply::MissingDependency) => self.pending.push(delta.id),
            Some(Apply::Applied | Apply::Unchanged) => {}
            None => return Ok(report),
        }
        let index = self
            .source
            .as_ref()
            .filter(|_| report.applied > 0)
            .and_then(|s| (s.len)(&self.replica).checked_sub(1));
        if let Some(row) = index {
            assert!(self.archive.insert(RowSpan {
                first: delta.id,
                row,
                len: 1
            }));
        } else {
            self.history.insert(delta.id, delta.payload);
        }
        if report.applied > 0 {
            self.retry(&mut report);
        }
        Ok(report)
    }

    fn is_new(&self, delta: &Delta) -> Result<bool, SyncError> {
        if delta.target != self.target {
            return Err(SyncError::WrongTarget);
        }
        if self.history.contains_key(&delta.id) || self.archive.get(delta.id).is_some() {
            return if self.load(delta.id).ok_or(SyncError::HistoryUnavailable)? == delta.payload {
                Ok(false)
            } else {
                Err(SyncError::ConflictingId)
            };
        }
        if delta.id.writer == self.writer {
            return Err(SyncError::ConflictingId);
        }
        Ok(true)
    }

    /// Defer all receipts until the entire batch, including newly resolvable
    /// dependencies, succeeds. On a protocol error or permanent rejection,
    /// `rollback` must restore the replica to its pre-batch state.
    ///
    /// ```
    /// use deltalith_protocol::{Apply, Session, TargetId};
    /// let target = TargetId([1;16]);
    /// let mut writer = Session::new(target, [1;16], (), |_, _| Ok::<_, ()>(Apply::Applied));
    /// let mut reader = Session::new(target, [2;16], Vec::new(), |rows, bytes| {
    ///     if bytes.is_empty() { return Err("empty row"); }
    ///     rows.push(bytes[0]);
    ///     Ok(Apply::Applied)
    /// });
    /// let deltas = writer.publish([vec![1], vec![]]).outgoing;
    ///
    /// let report = reader.receive_batch(deltas, Vec::clear)?;
    ///
    /// assert!(reader.replica.is_empty());
    /// assert_eq!(report.rejected, ["empty row"]);
    /// # Ok::<(), deltalith_protocol::SyncError>(())
    /// ```
    pub fn receive_batch(
        &mut self,
        deltas: Vec<Delta>,
        rollback: impl FnOnce(&mut R),
    ) -> Result<ReceiveReport<E>, SyncError> {
        let result = self.stage_batch(deltas);
        if !matches!(&result, Ok(report) if report.rejected.is_empty()) {
            rollback(&mut self.replica);
        }
        result
    }

    fn stage_batch(&mut self, deltas: Vec<Delta>) -> Result<ReceiveReport<E>, SyncError> {
        let mut incoming = BTreeMap::new();
        let mut queue = Vec::new();
        for delta in deltas {
            if self.is_new(&delta)? {
                if incoming.insert(delta.id, delta.payload).is_some() {
                    return Err(SyncError::ConflictingId);
                }
                queue.push(delta.id);
            }
        }
        let mut report = ReceiveReport::empty();
        if queue.is_empty() {
            return Ok(report);
        }
        queue.extend_from_slice(&self.pending);
        let mut rows = Vec::new();
        loop {
            let before = report.applied;
            let mut waiting = Vec::new();
            for id in queue {
                let bytes = incoming.get(&id).unwrap_or_else(|| &self.history[&id]);
                match report.record((self.apply)(&mut self.replica, bytes)) {
                    Some(Apply::MissingDependency) => waiting.push(id),
                    Some(Apply::Applied) => {
                        if let Some(source) = &self.source {
                            rows.push(RowSpan {
                                first: id,
                                row: (source.len)(&self.replica) - 1,
                                len: 1,
                            });
                        }
                    }
                    Some(Apply::Unchanged) => {}
                    None => {
                        report.applied = 0;
                        return Ok(report);
                    }
                }
            }
            queue = waiting;
            if queue.is_empty() || report.applied == before {
                break;
            }
        }
        self.pending = queue;
        for span in rows {
            assert!(self.archive.insert(span));
            incoming.remove(&span.first);
            self.history.remove(&span.first);
        }
        self.history.extend(incoming);
        Ok(report)
    }

    /// Deltas waiting for causal dependencies are retained across connections.
    /// If this count stays nonzero after exchanging all available history,
    /// the application needs another source for those dependencies.
    ///
    /// ```
    /// use deltalith_protocol::{Apply, Delta, DeltaId, Session, TargetId};
    /// let target = TargetId([0; 16]);
    /// let mut session = Session::new(target, [1; 16], (), |_, _| Ok::<_, ()>(Apply::MissingDependency));
    /// let id = DeltaId { writer: [2; 16], sequence: 1 };
    /// let _ = session.receive(Delta { target, id, payload: vec![42] })?;
    ///
    /// let pending = session.pending_count();
    ///
    /// assert_eq!(pending, 1);
    /// # Ok::<(), deltalith_protocol::SyncError>(())
    /// ```
    pub fn pending_count(&self) -> usize {
        self.pending.len()
    }

    fn retry(&mut self, report: &mut ReceiveReport<E>) {
        loop {
            let before = report.applied;
            self.pending.retain(|id| {
                let bytes = &self.history[id];
                match report.record((self.apply)(&mut self.replica, bytes)) {
                    Some(Apply::MissingDependency) => true,
                    Some(Apply::Applied) => {
                        if let Some(index) = self
                            .source
                            .as_ref()
                            .and_then(|source| (source.len)(&self.replica).checked_sub(1))
                        {
                            assert!(self.archive.insert(RowSpan {
                                first: *id,
                                row: index,
                                len: 1
                            }));
                            self.history.remove(id);
                        }
                        false
                    }
                    Some(Apply::Unchanged) => false,
                    None => {
                        self.history.remove(id);
                        false
                    }
                }
            });
            if report.applied == before {
                break;
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn upload_reads_local_and_imported_operations_from_the_archive() {
        let target = TargetId([1; 16]);
        let mut session = Session::new(target, [1; 16], Vec::<Vec<u8>>::new(), |_, _| {
            Ok::<_, ()>(Apply::Applied)
        })
        .with_archive([], Vec::len, |rows, i| rows.get(i).cloned());
        let mut queue = UploadQueue::default();
        session.replica.push(vec![42]);
        let imported = session.retain_applied(LogEntry {
            writer: [2; 16],
            payload: vec![42],
        });
        session.replica.extend([vec![1], vec![2]]);
        let local = session.publish([vec![1], vec![2]]).outgoing;
        queue.extend([imported.id]);
        queue.extend(local.iter().map(|delta| delta.id));

        let first = session.upload_page(&mut queue).unwrap();
        let second = session.upload_page(&mut queue).unwrap();

        assert!(session.history.is_empty());
        assert_eq!(first, [imported]);
        assert_eq!(second, local);
        assert!(session.upload_page(&mut queue).unwrap().is_empty());
    }

    #[test]
    fn backfill_reports_unavailable_history_without_returning_a_partial_upload() {
        let target = TargetId([1; 16]);
        let writer = [1; 16];
        let mut session = Session::new(target, writer, (), |_, _| Ok::<_, ()>(Apply::Applied));
        let committed = session.publish([vec![1]]);
        let missing = DeltaId {
            writer,
            sequence: 1,
        };
        let advertised = History::from([(committed.outgoing[0].id, vec![1]), (missing, vec![2])]);
        let request = DeltaRequest {
            target,
            ranges: Ranges::of(&advertised, &RowIndex::default()),
        };
        let receipts = session.subscribe();

        let result = session.backfill(&request);

        assert_eq!(result, Err(SyncError::HistoryUnavailable));
        assert_eq!(session.subscribe(), receipts);
    }

    #[test]
    fn resolved_dependencies_release_the_staged_payload() {
        let target = TargetId([1; 16]);
        let mut receiver = Session::new(target, [1; 16], Vec::<Vec<u8>>::new(), |rows, bytes| {
            if rows.is_empty() && bytes == [2] {
                return Ok::<_, ()>(Apply::MissingDependency);
            }
            rows.push(bytes.to_vec());
            Ok(Apply::Applied)
        })
        .with_archive([], Vec::len, |rows, i| rows.get(i).cloned());
        let mut sender = Session::new(target, [2; 16], (), |_, _| Ok::<_, ()>(Apply::Applied));
        let mut deltas = sender.publish([vec![1], vec![2]]).outgoing;
        let last = deltas.pop().unwrap();
        let _ = receiver.receive(last.clone()).unwrap();

        let report = receiver.receive(deltas.pop().unwrap()).unwrap();

        assert_eq!(report.applied, 2);
        assert_eq!(receiver.archive.get(last.id), Some(1));
        assert!(receiver.history.is_empty());
        assert_eq!(receiver.load(last.id), Some(last.payload));
    }

    #[test]
    fn a_permanent_rejection_on_retry_removes_the_deferred_receipt() {
        let target = TargetId([1; 16]);
        let mut receiver = Session::new(target, [1; 16], false, |ready, _| match *ready {
            false => Ok(Apply::MissingDependency),
            true => Err("invalid after resolving dependency"),
        });
        let mut sender = Session::new(target, [2; 16], (), |_, _| Ok::<_, ()>(Apply::Applied));
        let delta = sender.publish([vec![2]]).outgoing.pop().unwrap();
        let _ = receiver.receive(delta.clone()).unwrap();

        receiver.replica = true;
        let changes = receiver.publish([vec![1]]);

        assert_eq!(
            changes.received.rejected,
            ["invalid after resolving dependency"]
        );
        assert_eq!(receiver.pending_count(), 0);
        let Message::Subscribe(state) = receiver.subscribe() else {
            unreachable!()
        };
        assert!(!state.ranges.contains(delta.id));
    }

    #[test]
    fn a_local_commit_retries_its_dependents_and_only_publishes_the_local_payload() {
        let target = TargetId([1; 16]);
        let mut session = Session::new(target, [1; 16], Vec::<u8>::new(), |state, payload| {
            let &[previous, value] = payload else {
                return Err("invalid write");
            };
            if !state.contains(&previous) {
                return Ok(Apply::MissingDependency);
            }
            state.push(value);
            Ok(Apply::Applied)
        });
        let incoming = Delta {
            id: DeltaId {
                writer: [2; 16],
                sequence: 0,
            },
            target,
            payload: vec![1, 2],
        };
        let deferred = session.receive(incoming).unwrap();

        session.replica.push(1);
        let committed = session.publish([vec![0, 1]]);

        assert_eq!(deferred.applied, 0);
        assert_eq!(
            committed.outgoing,
            [Delta {
                id: DeltaId {
                    writer: [1; 16],
                    sequence: 0
                },
                target,
                payload: vec![0, 1]
            }]
        );
        assert_eq!(committed.received.applied, 1);
        assert!(committed.received.rejected.is_empty());
        assert_eq!(session.replica, [1, 2]);
    }
}
