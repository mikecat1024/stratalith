use crate::{Delta, TargetId};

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

    fn needs_retry(&mut self, outcome: Result<Apply, E>) -> bool {
        match outcome {
            Ok(Apply::Applied) => self.applied += 1,
            Ok(Apply::Unchanged) => {}
            Ok(Apply::MissingDependency) => return true,
            Err(error) => self.rejected.push(error),
        }
        false
    }
}

#[must_use]
pub struct LocalChanges<E> {
    pub outgoing: Vec<Delta>,
    pub received: ReceiveReport<E>,
}

#[derive(Debug, Eq, PartialEq)]
pub struct WrongTarget;

impl std::fmt::Display for WrongTarget {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("delta belongs to another sync target")
    }
}

impl std::error::Error for WrongTarget {}

/// A target's replica and its pending deliveries share a lifetime.
/// Each delivery and retry uses the apply function chosen at registration.
pub struct Session<R, E> {
    /// Edit through the replica's ordinary API, then publish the committed payloads.
    pub replica: R,
    target: TargetId,
    apply: fn(&mut R, &[u8]) -> Result<Apply, E>,
    pending: Vec<Vec<u8>>,
}

impl<R, E> Session<R, E> {
    /// ```
    /// # mod app { include!(concat!(env!("CARGO_MANIFEST_DIR"), "/examples/register/replica.rs")); }
    /// use stratalith_sync::{Session, TargetId};
    /// let target = TargetId([1; 16]);
    /// let register = app::Register::new(1);
    ///
    /// let session = Session::new(target, register, app::Register::apply);
    ///
    /// assert_eq!(session.replica.value(), 0);
    /// ```
    pub fn new(target: TargetId, replica: R, apply: fn(&mut R, &[u8]) -> Result<Apply, E>) -> Self {
        Self {
            replica,
            target,
            apply,
            pending: Vec::new(),
        }
    }

    /// Wraps operations already committed locally in delivery order. A local commit can
    /// also satisfy a pending incoming dependency, so publication retries pending deltas.
    ///
    /// ```
    /// # mod app { include!(concat!(env!("CARGO_MANIFEST_DIR"), "/examples/register/replica.rs")); }
    /// use stratalith_sync::{Session, TargetId};
    /// let target = TargetId([1; 16]);
    /// let mut session = Session::new(target, app::Register::new(1), app::Register::apply);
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
        let outgoing: Vec<_> = committed
            .into_iter()
            .map(|payload| Delta {
                target: self.target,
                payload,
            })
            .collect();
        let mut received = ReceiveReport::empty();
        if !outgoing.is_empty() {
            self.retry(&mut received);
        }
        LocalChanges { outgoing, received }
    }

    /// A delta for another target never reaches the replica or this pending queue.
    /// Receiving a delta produces no outgoing traffic.
    ///
    /// ```
    /// # mod app { include!(concat!(env!("CARGO_MANIFEST_DIR"), "/examples/register/replica.rs")); }
    /// use stratalith_sync::{Delta, Session, TargetId};
    /// let target = TargetId([1; 16]);
    /// let mut alice = app::Register::new(1);
    /// let mut session = Session::new(target, app::Register::new(2), app::Register::apply);
    /// let delta = Delta { target, payload: alice.write(42)? };
    ///
    /// let report = session.receive(delta)?;
    ///
    /// assert_eq!(report.applied, 1);
    /// assert!(report.rejected.is_empty());
    /// assert_eq!(session.replica.value(), 42);
    /// # Ok::<(), Box<dyn std::error::Error>>(())
    /// ```
    pub fn receive(&mut self, delta: Delta) -> Result<ReceiveReport<E>, WrongTarget> {
        if delta.target != self.target {
            return Err(WrongTarget);
        }
        let mut report = ReceiveReport::empty();
        if report.needs_retry((self.apply)(&mut self.replica, &delta.payload))
            && !self.pending.contains(&delta.payload)
        {
            self.pending.push(delta.payload);
        }
        if report.applied > 0 {
            self.retry(&mut report);
        }
        Ok(report)
    }

    fn retry(&mut self, report: &mut ReceiveReport<E>) {
        loop {
            let before = report.applied;
            self.pending
                .retain(|payload| report.needs_retry((self.apply)(&mut self.replica, payload)));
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
    fn a_local_commit_retries_its_dependents_and_only_publishes_the_local_payload() {
        let target = TargetId([1; 16]);
        let mut session = Session::new(target, Vec::<u8>::new(), |state, payload| {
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
                target,
                payload: vec![0, 1]
            }]
        );
        assert_eq!(committed.received.applied, 1);
        assert!(committed.received.rejected.is_empty());
        assert_eq!(session.replica, [1, 2]);
    }
}
