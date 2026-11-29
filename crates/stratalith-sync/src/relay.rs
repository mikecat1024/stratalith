use crate::{Message, TargetId};
use std::{collections::HashMap, hash::Hash};

/// A transport can deliver this message after releasing its lock on the relay.
#[must_use]
pub struct Delivery<Sender> {
    pub recipients: Vec<Sender>,
    pub message: Message,
}

/// The host assigns a stable ID to each open connection and owns its send handle.
pub struct Relay<Peer, Sender> {
    targets: HashMap<TargetId, HashMap<Peer, Sender>>,
}

impl<Peer, Sender> Default for Relay<Peer, Sender> {
    fn default() -> Self {
        Self {
            targets: HashMap::new(),
        }
    }
}

impl<Peer: Eq + Hash, Sender: Clone> Relay<Peer, Sender> {
    /// A subscription is acknowledged to its sender. A delta from a subscriber
    /// is delivered to every other current subscriber of the same target.
    ///
    /// ```
    /// use stratalith_sync::{Delta, Message, Relay, TargetId};
    /// let target = TargetId([1; 16]);
    /// let mut relay = Relay::default();
    /// let _ = relay.route(1, &"alice", Message::Subscribe(target))?;
    /// let _ = relay.route(2, &"bob", Message::Subscribe(target))?;
    /// let delta = Delta { target, payload: vec![42] };
    ///
    /// let delivery = relay.route(1, &"alice", Message::Delta(delta.clone()))?;
    ///
    /// assert_eq!(delivery.recipients, ["bob"]);
    /// assert_eq!(delivery.message, Message::Delta(delta));
    /// # Ok::<(), &'static str>(())
    /// ```
    pub fn route(
        &mut self,
        peer: Peer,
        sender: &Sender,
        message: Message,
    ) -> Result<Delivery<Sender>, &'static str> {
        match message {
            Message::Subscribe(target) => {
                self.targets
                    .entry(target)
                    .or_default()
                    .insert(peer, sender.clone());
                Ok(Delivery {
                    recipients: vec![sender.clone()],
                    message: Message::Subscribed(target),
                })
            }
            Message::Delta(delta) => {
                let peers = self
                    .targets
                    .get(&delta.target)
                    .filter(|peers| peers.contains_key(&peer))
                    .ok_or("publisher has not subscribed to this target")?;
                let recipients = peers
                    .iter()
                    .filter(|(id, _)| **id != peer)
                    .map(|(_, recipient)| recipient.clone())
                    .collect();
                Ok(Delivery {
                    recipients,
                    message: Message::Delta(delta),
                })
            }
            Message::Subscribed(_) => Err("unexpected subscription response from client"),
        }
    }

    /// Releases every subscription owned by the disconnected peer.
    ///
    /// ```
    /// use stratalith_sync::{Delta, Message, Relay, TargetId};
    /// let target = TargetId([1; 16]);
    /// let mut relay = Relay::default();
    /// let _ = relay.route(1, &(), Message::Subscribe(target))?;
    ///
    /// relay.disconnect(&1);
    ///
    /// let delta = Delta { target, payload: vec![42] };
    /// assert!(relay.route(1, &(), Message::Delta(delta)).is_err());
    /// # Ok::<(), &'static str>(())
    /// ```
    pub fn disconnect(&mut self, peer: &Peer) {
        self.targets.retain(|_, peers| {
            peers.remove(peer);
            !peers.is_empty()
        });
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::Delta;

    fn delta(target: TargetId) -> Message {
        Message::Delta(Delta {
            target,
            payload: vec![42],
        })
    }

    #[test]
    fn publishing_reaches_only_other_subscribers_of_the_same_target() {
        let first = TargetId([1; 16]);
        let second = TargetId([2; 16]);
        let mut relay = Relay::default();
        for (target, peer) in [(first, 1), (first, 2), (first, 2), (second, 2), (second, 3)] {
            let _ = relay
                .route(peer, &peer, Message::Subscribe(target))
                .unwrap();
        }

        let one = relay.route(1, &1, delta(first)).unwrap();
        let two = relay.route(2, &2, delta(second)).unwrap();
        let unauthorized = relay.route(1, &1, delta(second));

        assert_eq!(one.recipients, [2]);
        assert_eq!(two.recipients, [3]);
        assert!(unauthorized.is_err());
    }

    #[test]
    fn disconnect_releases_every_subscription_and_empty_target() {
        let mut relay = Relay::default();
        let targets = [TargetId([1; 16]), TargetId([2; 16])];
        for target in targets {
            let _ = relay.route(1, &(), Message::Subscribe(target)).unwrap();
        }

        relay.disconnect(&1);

        assert!(relay.targets.is_empty());
    }
}
