use crate::history::{DeltaRequest, Ranges};
use crate::{Delta, DeltaId, Message, TargetId};
use deltalith_store::{DeltaStore, MemoryStore, PutOutcome, StoredDelta};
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

impl<Peer: Eq + Hash, Sender: Clone, Store: DeltaStore> Relay<Peer, Sender, Store> {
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
        let mut future = std::pin::pin!(self.route_async(peer, sender, message));
        loop {
            match future.as_mut().poll(&mut Context::from_waker(&waker)) {
                Poll::Ready(result) => return result,
                Poll::Pending => thread::park(),
            }
        }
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
        match message {
            Message::Subscribe(state) => {
                let target = state.target;
                let history = self
                    .store
                    .load(target)
                    .await
                    .map_err(|source| RelayError::Load { target, source })?;
                let request = DeltaRequest {
                    target,
                    ranges: state.ranges.missing_from(&history),
                };
                let mut replies: Vec<_> = history
                    .into_iter()
                    .filter(|(id, _)| !state.ranges.contains(*id))
                    .filter_map(|(id, record)| {
                        let StoredDelta::Replay(payload) = record else {
                            return None;
                        };
                        Some(Delivery {
                            recipients: vec![sender.clone()],
                            message: Message::Delta(Delta {
                                target,
                                id,
                                payload,
                            }),
                        })
                    })
                    .collect();
                replies.push(Delivery {
                    recipients: vec![sender.clone()],
                    message: Message::Subscribed(request),
                });
                self.subscribers.entry(target).or_default().peers.insert(
                    peer,
                    Subscriber {
                        sender: sender.clone(),
                        known: state.ranges,
                    },
                );
                Ok(replies)
            }
            Message::Delta(delta) => {
                let subscriptions = self
                    .subscribers
                    .get_mut(&delta.target)
                    .filter(|subscriptions| subscriptions.peers.contains_key(&peer))
                    .ok_or(RelayError::Protocol(
                        "publisher has not subscribed to this target",
                    ))?;
                let target = delta.target;
                let id = delta.id;
                let outcome = self.store.put(&delta).await.map_err(|source| {
                    subscriptions.unconfirmed.insert(id);
                    RelayError::Unconfirmed { target, id, source }
                })?;
                let mut replies = Vec::new();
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
                Ok(replies)
            }
            Message::Subscribed(_) | Message::Persisted { .. } => Err(RelayError::Protocol(
                "unexpected relay response from client",
            )),
        }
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
