//! Lamport logical time for a single replica.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// One replica's logical clock. Observe received timestamps before issuing
/// the next local timestamp. The initial counter is zero.
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
pub struct LamportClock(u64);

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
impl Default for LamportClock {
    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r.time() == 0,))]
    fn default() -> Self {
        Self(0)
    }
}

#[cfg(verus_keep_ghost)]
verus! {
impl LamportClock {
    pub closed spec fn time(&self) -> u64 {
        self.0
    }
}
}

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
impl LamportClock {
    /// Incorporates a timestamp from a remote event. Duplicate and older
    /// observations leave the counter unchanged.
    ///
    /// ```
    /// use stratalith_crdt::lamport_clock::LamportClock;
    ///
    /// let mut clock = LamportClock::default();
    ///
    /// clock.observe(8);
    /// clock.observe(3);
    ///
    /// assert_eq!(clock.tick(), Some(9));
    /// ```
    #[cfg_attr(verus_keep_ghost, verus_spec(
        ensures
            final(self).time() == if old(self).time() < timestamp { timestamp } else { old(self).time() },
            old(self).time() <= final(self).time(), timestamp <= final(self).time(),
            timestamp <= old(self).time() ==> *final(self) == *old(self),
    ))]
    pub fn observe(&mut self, timestamp: u64) {
        self.0 = self.0.max(timestamp);
    }

    /// Returns the next timestamp without advancing the clock, or `None` if exhausted.
    /// A later observation can change the timestamp available to the next tick.
    ///
    /// ```
    /// use stratalith_crdt::lamport_clock::LamportClock;
    ///
    /// let mut clock = LamportClock::default();
    /// let pending = clock.next_timestamp().unwrap();
    /// assert_eq!(clock.tick(), Some(pending));
    /// ```
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r.is_none() == (self.time() == u64::MAX),
            r.is_some() ==> r.unwrap() == self.time() + 1,
    ))]
    pub fn next_timestamp(&self) -> Option<u64> {
        self.0.checked_add(1)
    }

    /// Issues a timestamp greater than every observed or previously issued
    /// timestamp. An exhausted clock returns `None` on every subsequent tick.
    ///
    /// ```
    /// use stratalith_crdt::lamport_clock::LamportClock;
    ///
    /// let mut clock = LamportClock::default();
    ///
    /// let first = clock.tick();
    /// let second = clock.tick();
    ///
    /// assert_eq!((first, second), (Some(1), Some(2)));
    /// ```
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r.is_none() == (old(self).time() == u64::MAX),
            r.is_none() ==> *final(self) == *old(self),
            r.is_some() ==> r.unwrap() == old(self).time() + 1 && final(self).time() == r.unwrap(),
    ))]
    pub fn tick(&mut self) -> Option<u64> {
        self.0 = self.next_timestamp()?;
        Some(self.0)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn previews_do_not_consume_time_or_reserve_a_timestamp() {
        let mut clock = LamportClock::default();
        assert_eq!(clock.next_timestamp(), Some(1));
        assert_eq!(clock.next_timestamp(), Some(1));
        clock.observe(8);
        assert_eq!(clock.next_timestamp(), Some(9));
        clock.observe(8);
        clock.observe(3);
        assert_eq!(clock.tick(), Some(9));
        assert_eq!(clock.next_timestamp(), Some(10));
    }

    #[test]
    fn exhausting_the_clock_never_wraps() {
        let mut clock = LamportClock::default();
        clock.observe(u64::MAX - 1);
        assert_eq!(clock.next_timestamp(), Some(u64::MAX));

        let ticks = [clock.tick(), clock.tick(), clock.tick()];

        assert_eq!(ticks, [Some(u64::MAX), None, None]);
        assert_eq!(clock.next_timestamp(), None);
    }
}
