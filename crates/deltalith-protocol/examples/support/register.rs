use deltalith_crdt::LwwRegister;
use deltalith_protocol::Apply;
use deltalith_store::{DeltaId, History};
use std::collections::{BTreeMap, BTreeSet};

type State = LwwRegister<(u64, u8), u8>;

/// This application synchronizes a single byte. Its wire format is the
/// Lamport counter (u64 LE), the writer ID (one byte), and the value.
pub struct Register {
    writer: u8,
    state: State,
}

impl Register {
    pub fn new(writer: u8) -> Self {
        Self {
            writer,
            state: LwwRegister::new((0, 0), 0),
        }
    }

    pub fn value(&self) -> u8 {
        *self.state.value()
    }

    pub fn write(&mut self, value: u8) -> Result<Vec<u8>, &'static str> {
        let next = self
            .state
            .timestamp()
            .0
            .checked_add(1)
            .ok_or("clock exhausted")?;
        let mut bytes = next.to_le_bytes().to_vec();
        bytes.extend([self.writer, value]);
        self.apply(&bytes)?;
        Ok(bytes)
    }

    fn decode(bytes: &[u8]) -> Result<State, &'static str> {
        let (counter, rest) = bytes.split_first_chunk().ok_or("missing timestamp")?;
        let &[writer, value] = rest else {
            return Err("invalid register write");
        };
        Ok(LwwRegister::new(
            (u64::from_le_bytes(*counter), writer),
            value,
        ))
    }

    /// Only an unambiguous history of register writes can be reduced to the
    /// maximum timestamp. Unknown frames or conflicting stamps retain the replay.
    pub fn subsumed(history: &History) -> BTreeSet<DeltaId> {
        let mut writes = BTreeMap::new();
        for (&id, bytes) in history {
            let Ok(write) = Self::decode(bytes) else {
                return BTreeSet::new();
            };
            if write.timestamp().0 == 0 {
                return BTreeSet::new();
            }
            writes.insert(id, write);
        }
        let Ok(Some(winner)) = LwwRegister::retained_write(&writes) else {
            return BTreeSet::new();
        };
        history.keys().filter(|id| *id != winner).copied().collect()
    }

    pub fn apply(&mut self, bytes: &[u8]) -> Result<Apply, &'static str> {
        let write = Self::decode(bytes)?;
        let before = *self.state.timestamp();
        self.state
            .merge(write)
            .map_err(|_| "conflicting timestamp")?;
        Ok(if *self.state.timestamp() == before {
            Apply::Unchanged
        } else {
            Apply::Applied
        })
    }
}
