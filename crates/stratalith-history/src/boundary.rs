#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
#[derive(Clone, Copy)]
pub enum HistoryCommand {
    Undo,
    Redo,
}

impl HistoryCommand {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        requires applied <= len,
        ensures
            r.is_some() ==> r.unwrap().0 < len && r.unwrap().1 <= len,
            match self {
                HistoryCommand::Undo => r.is_some() == (applied > 0)
                    && (r.is_some() ==> r.unwrap().0 + 1 == applied && r.unwrap().1 == r.unwrap().0),
                HistoryCommand::Redo => r.is_some() == (applied < len)
                    && (r.is_some() ==> r.unwrap().0 == applied && r.unwrap().1 == applied + 1),
            },
    ))]
    pub(crate) fn target(self, applied: usize, len: usize) -> Option<(usize, usize)> {
        match self {
            Self::Undo if applied > 0 => Some((applied - 1, applied - 1)),
            Self::Redo if applied < len => Some((applied, applied + 1)),
            _ => None,
        }
    }
}
