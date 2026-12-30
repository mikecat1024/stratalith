use crate::batch::Frame;
use crate::history::{DeltaRequest, Gaps, Ranges};
use crate::{Delta, DeltaId, Message, TargetId};
use deltalith_store::{BatchOutcome, DeltaStore, MemoryStore, PutOutcome};
use std::{
    collections::{BTreeSet, HashMap},
    fmt,
    hash::Hash,
};

/// A transport can deliver these messages after releasing its lock on the relay.
#[must_use]
pub struct Delivery<Sender> {
    pub recipients: Vec<Sender>,
    pub message: Message,
}

/// A single inbound frame. Keep the cursor between calls to `route_page`.
/// The final subscription reply is emitted only after the store scan succeeds.
pub struct Route {
    frame: Option<Frame>,
    after: Option<DeltaId>,
    gaps: Gaps,
}

impl From<Frame> for Route {
    fn from(frame: Frame) -> Self {
        Self {
            frame: Some(frame),
            after: None,
            gaps: Gaps::default(),
        }
    }
}

type PageResult<S, E> = Result<Option<Vec<Delivery<S>>>, RelayError<E>>;

#[cfg(not(target_family = "wasm"))]
fn wait_for_store<T>(future: impl Future<Output = T>) -> T {
    use std::sync::Arc;
    use std::task::{Context, Poll, Wake, Waker};
    use std::thread;

    struct WakeThread(thread::Thread);
    impl Wake for WakeThread {
        fn wake(self: Arc<Self>) {
            self.0.unpark();
        }
    }

    // Wake the synchronous caller if its store completes on another thread.
    let waker = Waker::from(Arc::new(WakeThread(thread::current())));
    let mut future = std::pin::pin!(future);
    loop {
        match future.as_mut().poll(&mut Context::from_waker(&waker)) {
            Poll::Ready(result) => return result,
            Poll::Pending => thread::park(),
        }
    }
}

struct Subscriber<Sender> {
    sender: Sender,
    /// The peer can already have deltas that have not yet reached the relay.
    known: Ranges,
}

struct Subscriptions<Peer, Sender> {
    peers: HashMap<Peer, Subscriber<Sender>>,
    // A remote store can commit and then time out. On a successful retry,
    // live peers still need these deltas even if the store reports a duplicate.
    unconfirmed: BTreeSet<DeltaId>,
}

impl<Peer, Sender> Default for Subscriptions<Peer, Sender> {
    fn default() -> Self {
        Self {
            peers: HashMap::new(),
            unconfirmed: BTreeSet::new(),
        }
    }
}

/// The host assigns an ID to each open connection. History belongs to the
/// target and stays available even while it has no subscribers.
pub struct Relay<Peer, Sender, Store = MemoryStore> {
    subscribers: HashMap<TargetId, Subscriptions<Peer, Sender>>,
    store: Store,
}

impl<Peer, Sender> Default for Relay<Peer, Sender> {
    fn default() -> Self {
        Self::with_store(MemoryStore::default())
    }
}

#[derive(Debug)]
pub enum RelayError<E> {
    Protocol(&'static str),
    ConflictingDelta {
        target: TargetId,
        id: DeltaId,
    },
    Load {
        target: TargetId,
        source: E,
    },
    Unconfirmed {
        target: TargetId,
        id: DeltaId,
        source: E,
    },
}

impl<E: fmt::Display> fmt::Display for RelayError<E> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Protocol(message) => f.write_str(message),
            Self::ConflictingDelta { target, id } => {
                write!(f, "conflicting delta {target:?}/{id:?}")
            }
            Self::Load { target, source } => write!(f, "loading {target:?}: {source}"),
            Self::Unconfirmed { target, id, source } => {
                write!(f, "unconfirmed delta {target:?}/{id:?}: {source}")
            }
        }
    }
}

impl<E: std::error::Error + 'static> std::error::Error for RelayError<E> {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            Self::Protocol(_) | Self::ConflictingDelta { .. } => None,
            Self::Load { source, .. } | Self::Unconfirmed { source, .. } => Some(source),
        }
    }
}

impl<Peer, Sender, Store: DeltaStore> Relay<Peer, Sender, Store> {
    /// History is loaded per target when a peer subscribes.
    ///
    /// ```
    /// use deltalith_store::MemoryStore;
    /// use deltalith_protocol::{Apply, Message, Relay, Session, TargetId};
    /// let session = Session::new(TargetId([1; 16]), [0; 16], (), |_, _| Ok::<_, ()>(Apply::Applied));
    ///
    /// let mut relay = Relay::with_store(MemoryStore::default());
    ///
    /// let replies = relay.route(1, &(), session.subscribe())?;
    /// assert!(matches!(replies[0].message, Message::Subscribed(_)));
    /// # Ok::<(), Box<dyn std::error::Error>>(())
    /// ```
    pub fn with_store(store: Store) -> Self {
        Self {
            subscribers: HashMap::new(),
            store,
        }
    }
}

impl<Peer: Eq + Hash + Clone, Sender: Clone, Store: DeltaStore> Relay<Peer, Sender, Store> {
    /// Registers a subscription and selects its replay from the same history.
    /// Deliver its replies in order. Live deliveries from concurrent publishers
    /// may interleave with the replay.
    ///
    /// ```
    /// use deltalith_protocol::{Apply, Session, Message, Relay, TargetId};
    /// let target = TargetId([1; 16]);
    /// let mut alice = Session::new(target, [1; 16], (), |_, _| Ok::<_, ()>(Apply::Applied));
    /// let bob = Session::new(target, [2; 16], (), |_, _| Ok::<_, ()>(Apply::Applied));
    /// let mut relay = Relay::default();
    /// let _ = relay.route(1, &"alice", alice.subscribe())?;
    /// let _ = relay.route(2, &"bob", bob.subscribe())?;
    /// let delta = alice.publish([vec![42]]).outgoing.pop().unwrap();
    ///
    /// let deliveries = relay.route(1, &"alice", Message::Delta(delta.clone()))?;
    ///
    /// assert_eq!(deliveries[0].recipients, ["bob"]);
    /// assert_eq!(deliveries[0].message, Message::Delta(delta));
    /// # Ok::<(), Box<dyn std::error::Error>>(())
    /// ```
    #[cfg(not(target_family = "wasm"))]
    pub fn route(
        &mut self,
        peer: Peer,
        sender: &Sender,
        message: Message,
    ) -> Result<Vec<Delivery<Sender>>, RelayError<Store::Error>> {
        wait_for_store(self.route_async(peer, sender, message))
    }

    /// Send each page before asking for the next one. An empty page may
    /// contain known receipts. Only `None` ends the request.
    ///
    /// ```
    /// use deltalith_protocol::{Apply, Route, Session, Relay, TargetId, batch::Frame};
    /// let mut relay = Relay::default();
    /// let peer = Session::new(TargetId([1;16]), [1;16], (), |_, _| Ok::<_, ()>(Apply::Applied));
    /// let mut route = Route::from(Frame::Single(peer.subscribe()));
    ///
    /// let page = relay.route_page(1, &(), &mut route)?;
    ///
    /// assert_eq!(page.unwrap().len(),1);
    /// assert!(relay.route_page(1,&(),&mut route)?.is_none());
    /// # Ok::<(), Box<dyn std::error::Error>>(())
    /// ```
    #[cfg(not(target_family = "wasm"))]
    pub fn route_page(
        &mut self,
        peer: Peer,
        sender: &Sender,
        route: &mut Route,
    ) -> PageResult<Sender, Store::Error> {
        wait_for_store(self.page_async(peer, sender, route))
    }

    /// Hosts with an event loop can await storage directly. A failed write
    /// produces no delivery or confirmation and identifies the retryable delta.
    ///
    /// ```
    /// use deltalith_protocol::{Apply, Message, Relay, Session, TargetId};
    /// # async fn example() -> Result<(), Box<dyn std::error::Error>> {
    /// let mut relay = Relay::default();
    /// let session = Session::new(TargetId([1; 16]), [0; 16], (), |_, _| Ok::<_, ()>(Apply::Applied));
    ///
    /// let replies = relay.route_async(1, &(), session.subscribe()).await?;
    ///
    /// assert!(matches!(replies[0].message, Message::Subscribed(_)));
    /// # Ok(()) }
    /// # let ready = std::pin::pin!(example()).as_mut().poll(&mut std::task::Context::from_waker(std::task::Waker::noop()));
    /// # assert!(matches!(ready, std::task::Poll::Ready(Ok(()))));
    /// ```
    pub async fn route_async(
        &mut self,
        peer: Peer,
        sender: &Sender,
        message: Message,
    ) -> Result<Vec<Delivery<Sender>>, RelayError<Store::Error>> {
        let mut replies = Vec::new();
        let mut route = Route::from(Frame::Single(message));
        while let Some(page) = self.page_async(peer.clone(), sender, &mut route).await? {
            replies.extend(page);
        }
        Ok(replies)
    }

    async fn page_async(
        &mut self,
        peer: Peer,
        sender: &Sender,
        route: &mut Route,
    ) -> PageResult<Sender, Store::Error> {
        let Some(frame) = route.frame.take() else {
            return Ok(None);
        };
        let deltas = match frame {
            Frame::Single(Message::Subscribe(state)) | Frame::Replay(state) => {
                let target = state.target;
                let history = self
                    .store
                    .sync_page(target, route.after, |id| state.ranges.contains(id))
                    .await
                    .map_err(|source| RelayError::Load { target, source })?;
                if route.after.is_none() {
                    // A writer may publish between pages. Register before
                    // releasing the relay lock so that no delivery is lost.
                    self.subscribers.entry(target).or_default().peers.insert(
                        peer,
                        Subscriber {
                            sender: sender.clone(),
                            known: state.ranges.clone(),
                        },
                    );
                }
                let mut page = Vec::new();
                if history.is_empty() {
                    let ranges = std::mem::take(&mut route.gaps).finish(&state.ranges);
                    page.push(Delivery {
                        recipients: vec![sender.clone()],
                        message: Message::Subscribed(DeltaRequest { target, ranges }),
                    });
                } else {
                    for (id, record) in history {
                        if route.after.is_some_and(|prev| id <= prev) {
                            return Err(RelayError::Protocol("non-advancing history cursor"));
                        }
                        route.gaps.observe(&state.ranges, id);
                        route.after = Some(id);
                        if let Some(payload) = record {
                            page.push(Delivery {
                                recipients: vec![sender.clone()],
                                message: Message::Delta(Delta {
                                    target,
                                    id,
                                    payload,
                                }),
                            });
                        }
                    }
                    route.frame = Some(Frame::Replay(state));
                }
                return Ok(Some(page));
            }
            Frame::Deltas(deltas) => deltas,
            Frame::Single(Message::Delta(delta)) => vec![delta],
            Frame::Single(Message::Subscribed(_) | Message::Persisted { .. }) => {
                return Err(RelayError::Protocol(
                    "unexpected relay response from client",
                ));
            }
        };
        let first = deltas.first().ok_or(RelayError::Protocol("empty upload"))?;
        let target = first.target;
        if deltas.len() > 256
            || deltas.iter().enumerate().any(|(i, d)| {
                d.target != target
                    || d.id.writer != first.id.writer
                    || first.id.sequence.checked_add(i as u64) != Some(d.id.sequence)
            })
        {
            return Err(RelayError::Protocol("invalid upload interval"));
        }
        let subscriptions = self
            .subscribers
            .get_mut(&target)
            .filter(|s| s.peers.contains_key(&peer))
            .ok_or(RelayError::Protocol(
                "publisher has not subscribed to this target",
            ))?;
        let written = if deltas.len() == 1 {
            self.store
                .put(first)
                .await
                .map(|outcome| BatchOutcome::Committed(vec![outcome]))
        } else {
            self.store.put_batch(&deltas).await
        };
        let outcomes = match written {
            Ok(BatchOutcome::Committed(outcomes)) if outcomes.len() == deltas.len() => outcomes,
            Ok(BatchOutcome::Conflict(id)) => {
                return Err(RelayError::ConflictingDelta { target, id });
            }
            Ok(_) => return Err(RelayError::Protocol("store did not accept an atomic batch")),
            Err(source) => {
                subscriptions
                    .unconfirmed
                    .extend(deltas.iter().map(|delta| delta.id));
                return Err(RelayError::Unconfirmed {
                    target,
                    id: first.id,
                    source,
                });
            }
        };
        let mut replies = Vec::new();
        for (delta, outcome) in deltas.into_iter().zip(outcomes) {
            let id = delta.id;
            if outcome == PutOutcome::Conflict {
                return Err(RelayError::ConflictingDelta { target, id });
            }
            let recovered = subscriptions.unconfirmed.remove(&id);
            if outcome == PutOutcome::Inserted || recovered {
                let recipients = subscriptions
                    .peers
                    .iter()
                    .filter(|(p, subscriber)| **p != peer && !subscriber.known.contains(id))
                    .map(|(_, subscriber)| subscriber.sender.clone())
                    .collect();
                replies.push(Delivery {
                    recipients,
                    message: Message::Delta(delta),
                });
            }
            if Store::DURABLE {
                replies.push(Delivery {
                    recipients: vec![sender.clone()],
                    message: Message::Persisted { target, id },
                });
            }
        }
        Ok(Some(replies))
    }

    /// Releases every subscription owned by the disconnected peer. Later
    /// subscribers can still fetch deltas published through this connection.
    ///
    /// ```
    /// use deltalith_protocol::{Apply, Session, Message, Relay, TargetId};
    /// let mut session = Session::new(TargetId([1; 16]), [2; 16], (), |_, _| Ok::<_, ()>(Apply::Applied));
    /// let mut relay = Relay::default();
    /// let _ = relay.route(1, &(), session.subscribe())?;
    /// let delta = session.publish([vec![42]]).outgoing.pop().unwrap();
    ///
    /// relay.disconnect(&1);
    ///
    /// assert!(relay.route(1, &(), Message::Delta(delta)).is_err());
    /// # Ok::<(), Box<dyn std::error::Error>>(())
    /// ```
    pub fn disconnect(&mut self, peer: &Peer) {
        self.subscribers.retain(|_, subscriptions| {
            subscriptions.peers.remove(peer);
            !subscriptions.peers.is_empty()
        });
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{DeltaId, SyncState};
    use deltalith_store::StoredHistory;
    use std::io;

    #[derive(Default)]
    struct LostCommitResponse(MemoryStore);

    impl DeltaStore for LostCommitResponse {
        type Error = io::Error;
        const DURABLE: bool = true;

        async fn load(&mut self, target: TargetId) -> io::Result<StoredHistory> {
            Ok(self.0.load(target).await.unwrap())
        }

        async fn put(&mut self, delta: &Delta) -> io::Result<PutOutcome> {
            match self.0.put(delta).await.unwrap() {
                PutOutcome::Inserted => Err(io::Error::other("commit response lost")),
                retry => Ok(retry),
            }
        }
    }

    #[test]
    fn failed_storage_returns_the_unconfirmed_id_before_any_delivery() {
        let target = TargetId([1; 16]);
        let mut relay = Relay::with_store(LostCommitResponse::default());
        let _ = relay.route(1, &1, subscribe(target)).unwrap();
        let Message::Delta(record) = delta(target) else {
            unreachable!()
        };
        let id = record.id;

        let result = relay.route(1, &1, Message::Delta(record));

        assert!(
            matches!(result, Err(RelayError::Unconfirmed { target: t, id: i, .. }) if t == target && i == id)
        );
    }

    #[test]
    fn retry_after_a_lost_commit_response_also_delivers_to_live_subscribers() {
        let target = TargetId([1; 16]);
        let mut relay = Relay::with_store(LostCommitResponse::default());
        let _ = relay.route(1, &1, subscribe(target)).unwrap();
        let _ = relay.route(2, &2, subscribe(target)).unwrap();
        let Message::Delta(record) = delta(target) else {
            unreachable!()
        };
        let id = record.id;
        relay
            .route(1, &1, Message::Delta(record.clone()))
            .err()
            .unwrap();

        let replies = relay.route(1, &1, Message::Delta(record.clone())).unwrap();

        assert_eq!(replies.len(), 2);
        assert_eq!(replies[0].recipients, [2]);
        assert_eq!(replies[0].message, Message::Delta(record));
        assert_eq!(replies[1].recipients, [1]);
        assert_eq!(replies[1].message, Message::Persisted { target, id });
    }

    fn delta(target: TargetId) -> Message {
        Message::Delta(Delta {
            target,
            id: DeltaId {
                writer: [1; 16],
                sequence: 0,
            },
            payload: vec![42],
        })
    }

    fn subscribe(target: TargetId) -> Message {
        Message::Subscribe(SyncState {
            target,
            ranges: Ranges::default(),
        })
    }

    #[test]
    fn publishing_reaches_only_other_subscribers_of_the_same_target() {
        let first = TargetId([1; 16]);
        let second = TargetId([2; 16]);
        let mut relay = Relay::default();
        for (target, peer) in [(first, 1), (first, 2), (first, 2), (second, 2), (second, 3)] {
            let _ = relay.route(peer, &peer, subscribe(target)).unwrap();
        }

        let one = relay.route(1, &1, delta(first)).unwrap();
        let two = relay.route(2, &2, delta(second)).unwrap();
        let unauthorized = relay.route(1, &1, delta(second));

        assert_eq!(one[0].recipients, [2]);
        assert_eq!(two[0].recipients, [3]);
        assert!(unauthorized.is_err());
    }

    #[test]
    fn replay_spans_pages_and_subscribes_before_a_concurrent_publish() {
        use crate::{Apply, Session};
        let target = TargetId([1; 16]);
        let mut relay = Relay::default();
        let mut origin = Session::new(target, [2; 16], (), |_, _| Ok::<_, ()>(Apply::Applied));
        let mut earlier = Session::new(target, [1; 16], (), |_, _| Ok::<_, ()>(Apply::Applied));
        let _ = relay.route(1, &1, origin.subscribe()).unwrap();
        let _ = relay.route(2, &2, earlier.subscribe()).unwrap();
        let deltas = origin.publish(vec![vec![7]; 600]).outgoing;
        for (index, delta) in deltas.iter().enumerate() {
            if ![1, 257, 599].contains(&index) {
                let _ = relay.route(1, &1, Message::Delta(delta.clone())).unwrap();
            }
        }
        let mut route = Route::from(Frame::Single(origin.subscribe()));
        let first = relay.route_page(3, &3, &mut route).unwrap().unwrap();
        let delta = earlier.publish([vec![4]]).outgoing.pop().unwrap();

        let concurrent = relay.route(2, &2, Message::Delta(delta)).unwrap();
        let mut pages = vec![first.len()];
        let mut requested = Vec::new();
        while let Some(page) = relay.route_page(3, &3, &mut route).unwrap() {
            pages.push(page.len());
            for reply in page {
                let Message::Subscribed(request) = reply.message else {
                    panic!("unexpected replay")
                };
                requested.extend(origin.backfill(&request).unwrap());
            }
        }

        assert!(concurrent[0].recipients.contains(&3));
        assert_eq!(pages, [0, 0, 0, 1]);
        assert_eq!(
            requested,
            [deltas[1].clone(), deltas[257].clone(), deltas[599].clone()]
        );
    }

    #[test]
    fn conflicting_batch_has_no_live_or_replayable_prefix() {
        let target = TargetId([1; 16]);
        let mut relay = Relay::default();
        let _ = relay.route(1, &1, subscribe(target)).unwrap();
        let _ = relay.route(2, &2, subscribe(target)).unwrap();
        let Message::Delta(first) = delta(target) else {
            unreachable!()
        };
        let last = Delta {
            id: DeltaId {
                sequence: 1,
                ..first.id
            },
            ..first.clone()
        };
        let _ = relay.route(1, &1, Message::Delta(last.clone())).unwrap();
        let conflict = Delta {
            payload: vec![3],
            ..last.clone()
        };
        let mut route = Route::from(Frame::Deltas(vec![first, conflict]));

        let result = relay.route_page(1, &1, &mut route);
        let replay = relay.route(3, &3, subscribe(target)).unwrap();

        assert!(matches!(result, Err(RelayError::ConflictingDelta { .. })));
        assert_eq!(replay.len(), 2);
        assert_eq!(replay[0].message, Message::Delta(last));
    }

    #[test]
    fn disconnect_releases_every_subscription_and_empty_target() {
        let mut relay = Relay::default();
        let targets = [TargetId([1; 16]), TargetId([2; 16])];
        for target in targets {
            let _ = relay.route(1, &(), subscribe(target)).unwrap();
        }

        relay.disconnect(&1);

        assert!(relay.subscribers.is_empty());
    }

    #[test]
    fn an_upload_only_reaches_subscribers_that_did_not_advertise_its_id() {
        use crate::{Apply, Session};
        let target = TargetId([1; 16]);
        let mut alice = Session::new(target, [1; 16], (), |_, _| Ok::<_, ()>(Apply::Applied));
        let mut bob = Session::new(target, [2; 16], (), |_, _| Ok::<_, ()>(Apply::Applied));
        let shared = alice.publish([vec![42]]).outgoing.pop().unwrap();
        let _ = bob.receive(shared.clone()).unwrap();
        let mut relay = Relay::default();
        let _ = relay.route(1, &1, alice.subscribe()).unwrap();
        let _ = relay.route(2, &2, bob.subscribe()).unwrap();
        let _ = relay.route(3, &3, subscribe(target)).unwrap();

        let first = relay.route(1, &1, Message::Delta(shared.clone())).unwrap();
        let duplicate = relay.route(2, &2, Message::Delta(shared)).unwrap();

        assert_eq!(first[0].recipients, [3]);
        assert!(duplicate.is_empty());
    }
}
