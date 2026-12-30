use crate::{EditError, PositionError, collaboration::ApplyError};

#[derive(Debug)]
pub enum EditorError {
    Edit(EditError),
    SharedOperation(ApplyError),
    InvalidWriter,
    MissingUndoPage(usize),
    InvalidStructure,
    ClockExhausted,
}

impl From<EditError> for EditorError {
    fn from(error: EditError) -> Self {
        Self::Edit(error)
    }
}

impl From<PositionError> for EditorError {
    fn from(error: PositionError) -> Self {
        Self::Edit(error.into())
    }
}

impl From<ApplyError> for EditorError {
    fn from(error: ApplyError) -> Self {
        Self::SharedOperation(error)
    }
}

impl std::fmt::Display for EditorError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Edit(error) => error.fmt(f),
            Self::SharedOperation(error) => error.fmt(f),
            Self::MissingUndoPage(index) => write!(f, "Load undo page {index} before continuing"),
            Self::InvalidStructure => {
                f.write_str("Remote operation violates the document structure")
            }
            Self::InvalidWriter => {
                f.write_str("a shared session requires a fresh nonzero writer ID")
            }
            Self::ClockExhausted => f.write_str("shared document logical clock exhausted"),
        }
    }
}

impl std::error::Error for EditorError {}
