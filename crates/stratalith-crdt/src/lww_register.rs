use std::cmp::Ordering;
use std::collections::BTreeMap;
#[cfg(verus_keep_ghost)]
use vstd::{prelude::*, std_specs::cmp::{OrdSpec, PartialEqSpec}};

/// Two different values claimed the same timestamp.
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
#[derive(Debug, Eq, PartialEq)]
pub struct ConflictingTimestamp;

impl std::fmt::Display for ConflictingTimestamp {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("different register values have the same timestamp")
    }
}

impl std::error::Error for ConflictingTimestamp {}

/// Last-writer-wins register. Each write needs a unique, totally ordered
/// timestamp, typically a Lamport counter paired with a replica or operation ID.
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
#[derive(Clone)]
pub struct LwwRegister<Timestamp, T> {
    timestamp: Timestamp,
    value: T,
}

#[cfg(verus_keep_ghost)]
verus! {
impl<Timestamp, T> LwwRegister<Timestamp, T> {
    pub closed spec fn stamp(&self) -> Timestamp {
        self.timestamp
    }

    pub closed spec fn stored(&self) -> T {
        self.value
    }
}
}

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
impl<Timestamp, T> LwwRegister<Timestamp, T> {
    /// ```
    /// use stratalith_crdt::LwwRegister;
    ///
    /// let timestamp = (1, "alice");
    ///
    /// let register = LwwRegister::new(timestamp, 42);
    ///
    /// assert_eq!(register.value(), &42);
    /// ```
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r.stamp() == timestamp, r.stored() == value,
    ))]
    pub fn new(timestamp: Timestamp, value: T) -> Self {
        Self { timestamp, value }
    }

    /// ```
    /// use stratalith_crdt::LwwRegister;
    ///
    /// let register = LwwRegister::new((1, "alice"), 42);
    ///
    /// let current = register.value();
    ///
    /// assert_eq!(*current, 42);
    /// ```
    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures *r == self.stored()))]
    pub fn value(&self) -> &T {
        &self.value
    }

    /// The timestamp of the retained write, including after out-of-order merges.
    ///
    /// ```
    /// use stratalith_crdt::LwwRegister;
    /// let mut register = LwwRegister::new((2, 'a'), 42);
    /// register.merge(LwwRegister::new((1, 'b'), 17))?;
    ///
    /// let timestamp = register.timestamp();
    ///
    /// assert_eq!(*timestamp, (2, 'a'));
    /// # Ok::<(), stratalith_crdt::ConflictingTimestamp>(())
    /// ```
    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures *r == self.stamp()))]
    pub fn timestamp(&self) -> &Timestamp {
        &self.timestamp
    }
}

impl<Timestamp: Ord, T: Eq> LwwRegister<Timestamp, T> {
    /// Select the one write sufficient for replay onto any register sharing
    /// the baseline. A history containing different values at the same
    /// timestamp cannot be compacted. The keys identify writes independently
    /// of their timestamps.
    ///
    /// ```
    /// use std::collections::BTreeMap;
    /// use stratalith_crdt::LwwRegister;
    /// let writes = BTreeMap::from([
    ///     ("first", LwwRegister::new((1, 'a'), 42)),
    ///     ("concurrent", LwwRegister::new((1, 'b'), 17)),
    /// ]);
    ///
    /// let retained = LwwRegister::retained_write(&writes)?;
    ///
    /// assert_eq!(retained, Some(&"concurrent"));
    /// # Ok::<(), stratalith_crdt::ConflictingTimestamp>(())
    /// ```
    pub fn retained_write<Id>(
        writes: &BTreeMap<Id, Self>,
    ) -> Result<Option<&Id>, ConflictingTimestamp> {
        let mut timestamps = BTreeMap::new();
        for (id, write) in writes {
            if let Some((_, previous)) = timestamps.insert(&write.timestamp, (id, &write.value)) {
                if previous != &write.value {
                    return Err(ConflictingTimestamp);
                }
            }
        }
        Ok(timestamps.last_key_value().map(|(_, &(id, _))| id))
    }

    /// Keeps the value with the greater timestamp. Replaying the same write
    /// is idempotent. A conflicting timestamp leaves the register unchanged.
    ///
    /// ```
    /// use stratalith_crdt::LwwRegister;
    ///
    /// let mut register = LwwRegister::new((1, "alice"), 42);
    /// let concurrent = LwwRegister::new((1, "bob"), 17);
    ///
    /// register.merge(concurrent).unwrap();
    ///
    /// assert_eq!(register.value(), &17);
    /// ```
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires Timestamp::obeys_cmp_spec(), T::obeys_eq_spec(),
        ensures ({
            let order = other.stamp().cmp_spec(&old(self).stamp());
            &&& *final(self) == if order == Ordering::Greater { other } else { *old(self) }
            &&& r.is_err() == (order == Ordering::Equal && !old(self).stored().eq_spec(&other.stored()))
        }),
    ))]
    pub fn merge(&mut self, other: Self) -> Result<(), ConflictingTimestamp> {
        match other.timestamp.cmp(&self.timestamp) {
            Ordering::Greater => *self = other,
            Ordering::Equal if self.value != other.value => return Err(ConflictingTimestamp),
            Ordering::Less | Ordering::Equal => {}
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn replicas_merge_concurrent_writes_and_replayed_snapshots_in_any_order() {
        let mut alice = LwwRegister::new((2, 'a'), 10);
        let mut bob = LwwRegister::new((2, 'b'), 20);
        let older = LwwRegister::new((1, 'c'), 30);
        let alice_write = alice.clone();
        let bob_write = bob.clone();

        alice.merge(older.clone()).unwrap();
        alice.merge(bob_write.clone()).unwrap();
        bob.merge(alice_write).unwrap();
        bob.merge(older).unwrap();
        alice.merge(bob_write).unwrap();

        assert_eq!(alice.value(), &20);
        assert_eq!(alice.value(), bob.value());
    }

    #[test]
    fn conflicting_values_at_the_same_timestamp_preserve_the_register() {
        let mut register = LwwRegister::new((1, 'a'), 10);

        let conflict = register.merge(LwwRegister::new((1, 'a'), 11));

        assert_eq!(conflict, Err(ConflictingTimestamp));
        assert_eq!(register.value(), &10);
    }
}
