use crate::{NodeId, PositionError};

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
#[derive(Debug)]
pub enum EditError {
    Document(crate::DocumentError),
    Position(PositionError),
    ExpectedParagraph(NodeId),
    NotAdjacentParagraphs,
    CannotMoveListItem(NodeId),
    IncompatibleBlockContents,
}

impl From<crate::DocumentError> for EditError {
    fn from(error: crate::DocumentError) -> Self {
        Self::Document(error)
    }
}

impl From<PositionError> for EditError {
    fn from(error: PositionError) -> Self {
        Self::Position(error)
    }
}
