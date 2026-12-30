//! Immutable, per-target delta storage. Payloads are opaque to every adapter.

#![deny(unsafe_code)]

use std::collections::{BTreeMap, HashMap, btree_map::Entry};
use std::convert::Infallible;

pub mod compression;
pub mod index;
pub mod page;
#[cfg(feature = "sqlite")]
mod sqlite;
#[cfg(feature = "sqlite")]
pub use sqlite::SqliteStore;

/// Identifies a synchronized object with a shared starting state.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct TargetId(pub [u8; 16]);

impl std::str::FromStr for TargetId {
    type Err = &'static str;

    /// The 32 hexadecimal digits follow the byte order used on the wire.
    ///
    /// ```
    /// use deltalith_store::TargetId;
    /// let hex = "000102030405060708090a0B0c0D0e0F";
    ///
    /// let target = hex.parse::<TargetId>()?;
    ///
    /// assert_eq!(target.0, [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]);
    /// # Ok::<(), &'static str>(())
    /// ```
    fn from_str(hex: &str) -> Result<Self, Self::Err> {
        const INVALID: &str = "expected a 32-digit hex target";
        // from_str_radix also accepts a leading plus sign.
        if hex.len() != 32 || hex.starts_with('+') {
            return Err(INVALID);
        }
        let id = u128::from_str_radix(hex, 16).map_err(|_| INVALID)?;
        Ok(Self(id.to_be_bytes()))
    }
}

/// Stable across deliveries, including forwarding by another replica.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct DeltaId {
    pub writer: [u8; 16],
    pub sequence: u64,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Delta {
    pub target: TargetId,
    pub id: DeltaId,
    pub payload: Vec<u8>,
}

pub type History = BTreeMap<DeltaId, Vec<u8>>;

/// A subsumed ID is still bound to its original bytes for persistence retries.
/// Replaying the remaining deltas supplies its effect to any replica.
#[derive(Debug, PartialEq, Eq)]
pub enum StoredDelta {
    Replay(Vec<u8>),
    Subsumed,
}

pub type StoredHistory = BTreeMap<DeltaId, StoredDelta>;

/// Every receipt appears once. A missing payload denotes a known or subsumed ID.
pub type SyncPage = BTreeMap<DeltaId, Option<Vec<u8>>>;

const PAGE_BYTES: usize = 1024 * 1024;

struct PageEntry<'a> {
    id: DeltaId,
    payload: Option<&'a [u8]>,
}

fn page_from<'a>(
    records: impl Iterator<Item = PageEntry<'a>>,
    known: impl Fn(DeltaId) -> bool,
) -> SyncPage {
    let mut page = SyncPage::new();
    let mut bytes = 0usize;
    for PageEntry { id, payload } in records.take(256) {
        let payload = payload.filter(|_| !known(id));
        bytes = bytes.saturating_add(payload.map_or(0, <[u8]>::len));
        if bytes > PAGE_BYTES && !page.is_empty() {
            break;
        }
        page.insert(id, payload.map(<[u8]>::to_vec));
    }
    page
}

fn after_id(after: Option<DeltaId>) -> std::ops::Bound<DeltaId> {
    after.map_or(std::ops::Bound::Unbounded, std::ops::Bound::Excluded)
}

#[derive(Debug, PartialEq, Eq)]
pub enum PutOutcome {
    Inserted,
    AlreadyPresent,
    /// The ID is already bound to different bytes. The original is preserved.
    Conflict,
}

/// Outcomes are in input order. A conflict leaves the entire batch uncommitted.
#[derive(Debug, PartialEq, Eq)]
pub enum BatchOutcome {
    Committed(Vec<PutOutcome>),
    Conflict(DeltaId),
    Unsupported,
}

/// A key is scoped to one target. Inserts must be atomic across all writers.
/// An identical retry succeeds even after a previous response was lost.
/// Futures may use a host's local event loop (for instance in a Worker).
#[allow(async_fn_in_trait)]
pub trait DeltaStore {
    type Error: std::error::Error;
    /// Successful writes survive a process restart if this is true.
    const DURABLE: bool;

    /// Return every known ID for this target. Include the payload for each
    /// delta needed for replay and a receipt marker for each subsumed delta.
    /// Fetch all backend pages or return an error before exposing partial history.
    ///
    /// ```
    /// use deltalith_store::{DeltaStore, MemoryStore, TargetId};
    /// # async fn example() -> Result<(), std::convert::Infallible> {
    /// let mut store = MemoryStore::default();
    ///
    /// let history = store.load(TargetId([0; 16])).await?;
    ///
    /// assert!(history.is_empty());
    /// # Ok(()) }
    /// # let ready = std::pin::pin!(example()).as_mut().poll(&mut std::task::Context::from_waker(std::task::Waker::noop()));
    /// # assert!(matches!(ready, std::task::Poll::Ready(Ok(()))));
    /// ```
    async fn load(&mut self, target: TargetId) -> Result<StoredHistory, Self::Error>;

    /// Return a sorted prefix of IDs after the exclusive cursor, including
    /// receipts without payloads for gap detection. An empty page ends replay.
    /// The default implementation is for stores with only a full read API.
    ///
    /// ```
    /// use deltalith_store::{DeltaStore, MemoryStore, TargetId};
    /// # async fn example() -> Result<(), std::convert::Infallible> {
    /// let mut store = MemoryStore::default();
    ///
    /// let history = store.sync_page(TargetId([0; 16]), None, |_| false).await?;
    ///
    /// assert!(history.is_empty());
    /// # Ok(()) }
    /// # let ready = std::pin::pin!(example()).as_mut().poll(&mut std::task::Context::from_waker(std::task::Waker::noop()));
    /// # assert!(matches!(ready, std::task::Poll::Ready(Ok(()))));
    /// ```
    async fn sync_page(
        &mut self,
        target: TargetId,
        after: Option<DeltaId>,
        known: impl Fn(DeltaId) -> bool,
    ) -> Result<SyncPage, Self::Error> {
        let history = self.load(target).await?;
        let records = history
            .range((after_id(after), std::ops::Bound::Unbounded))
            .map(|(&id, record)| PageEntry {
                id,
                payload: match record {
                    StoredDelta::Replay(bytes) => Some(bytes.as_slice()),
                    StoredDelta::Subsumed => None,
                },
            });
        Ok(page_from(records, known))
    }

    /// Accept a whole transport frame atomically. Stores without a transaction
    /// implementation reject it before writing the first row.
    ///
    /// ```
    /// use deltalith_store::{DeltaStore, MemoryStore, BatchOutcome, Delta, DeltaId, TargetId};
    /// # async fn example() -> Result<(),std::convert::Infallible> {
    /// let mut store = MemoryStore::default();
    /// let id = DeltaId {writer: [1;16], sequence: 0};
    /// let delta = Delta {id, target: TargetId([3;16]), payload: vec![1]};
    /// let other = Delta {payload: vec![2], ..delta.clone()};
    ///
    /// let outcome = store.put_batch(&[delta, other]).await?;
    ///
    /// assert_eq!(outcome, BatchOutcome::Conflict(id));
    /// # Ok(()) }
    /// # let ready = std::pin::pin!(example()).as_mut().poll(&mut std::task::Context::from_waker(std::task::Waker::noop()));
    /// # assert!(matches!(ready, std::task::Poll::Ready(Ok(()))));
    /// ```
    async fn put_batch(&mut self, _deltas: &[Delta]) -> Result<BatchOutcome, Self::Error> {
        Ok(BatchOutcome::Unsupported)
    }

    /// An error leaves the caller without confirmation. Retry with the same bytes.
    ///
    /// ```
    /// use deltalith_store::{Delta, DeltaId, DeltaStore, MemoryStore, PutOutcome, TargetId};
    /// # async fn example() -> Result<(), std::convert::Infallible> {
    /// let mut store = MemoryStore::default();
    /// let id = DeltaId { writer: [1; 16], sequence: 0 };
    /// let delta = Delta { target: TargetId([0; 16]), id, payload: vec![42] };
    /// store.put(&delta).await?;
    ///
    /// let retry = store.put(&delta).await?;
    ///
    /// assert_eq!(retry, PutOutcome::AlreadyPresent);
    /// # Ok(()) }
    /// # let ready = std::pin::pin!(example()).as_mut().poll(&mut std::task::Context::from_waker(std::task::Waker::noop()));
    /// # assert!(matches!(ready, std::task::Poll::Ready(Ok(()))));
    /// ```
    async fn put(&mut self, delta: &Delta) -> Result<PutOutcome, Self::Error>;
}

#[derive(Default)]
pub struct MemoryStore(HashMap<TargetId, History>);

impl DeltaStore for MemoryStore {
    type Error = Infallible;
    const DURABLE: bool = false;

    async fn load(&mut self, target: TargetId) -> Result<StoredHistory, Infallible> {
        Ok(self
            .0
            .get(&target)
            .into_iter()
            .flatten()
            .map(|(&id, bytes)| (id, StoredDelta::Replay(bytes.clone())))
            .collect())
    }

    async fn sync_page(
        &mut self,
        target: TargetId,
        after: Option<DeltaId>,
        known: impl Fn(DeltaId) -> bool,
    ) -> Result<SyncPage, Infallible> {
        let Some(history) = self.0.get(&target) else {
            return Ok(SyncPage::new());
        };
        let records = history
            .range((after_id(after), std::ops::Bound::Unbounded))
            .map(|(&id, bytes)| PageEntry {
                id,
                payload: Some(bytes.as_slice()),
            });
        Ok(page_from(records, known))
    }

    async fn put_batch(&mut self, deltas: &[Delta]) -> Result<BatchOutcome, Infallible> {
        let mut incoming = HashMap::new();
        for delta in deltas {
            let stored = self
                .0
                .get(&delta.target)
                .and_then(|history| history.get(&delta.id));
            let previous = incoming.insert((delta.target, delta.id), &delta.payload);
            if stored
                .or(previous)
                .is_some_and(|bytes| *bytes != delta.payload)
            {
                return Ok(BatchOutcome::Conflict(delta.id));
            }
        }
        let mut outcomes = Vec::with_capacity(deltas.len());
        for delta in deltas {
            outcomes.push(self.put(delta).await?);
        }
        Ok(BatchOutcome::Committed(outcomes))
    }

    async fn put(&mut self, delta: &Delta) -> Result<PutOutcome, Infallible> {
        let history = self.0.entry(delta.target).or_default();
        Ok(match history.entry(delta.id) {
            Entry::Vacant(entry) => {
                entry.insert(delta.payload.clone());
                PutOutcome::Inserted
            }
            Entry::Occupied(entry) if entry.get() == &delta.payload => PutOutcome::AlreadyPresent,
            Entry::Occupied(_) => PutOutcome::Conflict,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::TargetId;

    #[test]
    fn target_rejects_wrong_lengths_and_non_hex_digits() {
        for hex in [
            "0000000000000000000000000000000",
            "000000000000000000000000000000000",
            "+0000000000000000000000000000000",
            "0000000000000000000000000000000g",
        ] {
            let target = hex.parse::<TargetId>();

            assert!(target.is_err(), "{hex}");
        }
    }
}
