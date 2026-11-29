use crate::history::{DeltaRequest, History, Ranges};
use crate::{Delta, Message, TargetId};
use std::{collections::HashMap, hash::Hash};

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

/// The host assigns an ID to each open connection. History belongs to the
/// target and stays available even while it has no subscribers.
pub struct Relay<Peer, Sender> {
    subscribers: HashMap<TargetId, HashMap<Peer, Subscriber<Sender>>>,
    history: HashMap<TargetId, History>,
}

impl<Peer, Sender> Default for Relay<Peer, Sender> {
    fn default() -> Self {
        Self {
            subscribers: HashMap::new(),
            history: HashMap::new(),
        }
    }
}

impl<Peer: Eq + Hash, Sender: Clone> Relay<Peer, Sender> {
    /// Registers a subscription and selects its replay from the same history.
    /// Deliver its replies in order. Live deliveries from concurrent publishers
    /// may interleave with the replay.
    ///
    /// ```
    /// use stratalith_sync::{Apply, Session, Message, Relay, TargetId};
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
    /// # Ok::<(), &'static str>(())
    /// ```
    pub fn route(
        &mut self,
        peer: Peer,
        sender: &Sender,
        message: Message,
    ) -> Result<Vec<Delivery<Sender>>, &'static str> {
        match message {
            Message::Subscribe(state) => {
                let target = state.target;
                let empty = History::new();
                let history = self.history.get(&target).unwrap_or(&empty);
                let mut replies: Vec<_> = history
                    .iter()
                    .filter(|(id, _)| !state.ranges.contains(**id))
                    .map(|(&id, payload)| Delivery {
                        recipients: vec![sender.clone()],
                        message: Message::Delta(Delta {
                            target,
                            id,
                            payload: payload.clone(),
                        }),
                    })
                    .collect();
                let request = DeltaRequest {
                    target,
                    ranges: state.ranges.missing_from(history),
                };
                replies.push(Delivery {
                    recipients: vec![sender.clone()],
                    message: Message::Subscribed(request),
                });
                self.subscribers.entry(target).or_default().insert(
                    peer,
                    Subscriber {
                        sender: sender.clone(),
                        known: state.ranges,
                    },
                );
                Ok(replies)
            }
            Message::Delta(delta) => {
                let peers = self
                    .subscribers
                    .get(&delta.target)
                    .filter(|peers| peers.contains_key(&peer))
                    .ok_or("publisher has not subscribed to this target")?;
                let history = self.history.entry(delta.target).or_default();
                if let Some(stored) = history.get(&delta.id) {
                    return if *stored == delta.payload {
                        Ok(Vec::new())
                    } else {
                        Err("conflicting delta ID")
                    };
                }
                history.insert(delta.id, delta.payload.clone());
                let recipients = peers
                    .iter()
                    .filter(|(id, subscriber)| **id != peer && !subscriber.known.contains(delta.id))
                    .map(|(_, subscriber)| subscriber.sender.clone())
                    .collect();
                Ok(vec![Delivery {
                    recipients,
                    message: Message::Delta(delta),
                }])
            }
            Message::Subscribed(_) => Err("unexpected subscription response from client"),
        }
    }

    /// Releases every subscription owned by the disconnected peer. Later
    /// subscribers can still fetch deltas published through this connection.
    ///
    /// ```
    /// use stratalith_sync::{Apply, Session, Message, Relay, TargetId};
    /// let mut session = Session::new(TargetId([1; 16]), [2; 16], (), |_, _| Ok::<_, ()>(Apply::Applied));
    /// let mut relay = Relay::default();
    /// let _ = relay.route(1, &(), session.subscribe())?;
    /// let delta = session.publish([vec![42]]).outgoing.pop().unwrap();
    ///
    /// relay.disconnect(&1);
    ///
    /// assert!(relay.route(1, &(), Message::Delta(delta)).is_err());
    /// # Ok::<(), &'static str>(())
    /// ```
    pub fn disconnect(&mut self, peer: &Peer) {
        self.subscribers.retain(|_, peers| {
            peers.remove(peer);
            !peers.is_empty()
        });
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{DeltaId, SyncState};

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
        assert!(relay.history.is_empty());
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
