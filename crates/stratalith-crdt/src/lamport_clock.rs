//! Lamport logical time for a single replica.

/// One replica's logical clock. Observe received timestamps before issuing
/// the next local timestamp. The initial counter is zero.
#[derive(Clone, Default)]
pub struct LamportClock(u64);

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
    pub fn observe(&mut self, timestamp: u64) {
        self.0 = self.0.max(timestamp);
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
    pub fn tick(&mut self) -> Option<u64> {
        self.0 = self.0.checked_add(1)?;
        Some(self.0)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn exhausting_the_clock_never_wraps() {
        let mut clock = LamportClock::default();
        clock.observe(u64::MAX - 1);

        let ticks = [clock.tick(), clock.tick(), clock.tick()];

        assert_eq!(ticks, [Some(u64::MAX), None, None]);
    }
}
