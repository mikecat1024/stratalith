use super::{
    Document, DocumentError, PositionError, relocate::MoveError, text::ReplaceError, wrap::EditHandler,
};
use crate::{Edit, EditError, remap::Change};
use std::marker::PhantomData;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

// Both paths report the same errors for edits handled by the staged tree.
// Only regular transactions can dispatch additional editor commands.
#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
pub(crate) trait Fallback {
    fn other(doc: &mut Document, edit: Edit, changes: &mut Vec<Change>) -> Result<(), EditError>;
}

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
pub struct Handler<F>(PhantomData<F>);

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
impl<F: Fallback> EditHandler for Handler<F> {
    type Error = EditError;

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r == match error {
            ReplaceError::Missing(id) => EditError::Position(PositionError::NodeNotFound(id)),
            ReplaceError::Incompatible => EditError::IncompatibleBlockContents,
        },
    ))]
    fn replace_error(error: ReplaceError) -> EditError {
        match error {
            ReplaceError::Missing(id) => EditError::Position(PositionError::NodeNotFound(id)),
            ReplaceError::Incompatible => EditError::IncompatibleBlockContents,
        }
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == EditError::Document(error)))]
    fn document_error(error: DocumentError) -> EditError {
        EditError::Document(error)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == EditError::Position(error)))]
    fn position_error(error: PositionError) -> EditError {
        EditError::Position(error)
    }

    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r == match error {
            MoveError::Missing(id) => EditError::Position(PositionError::NodeNotFound(id)),
            MoveError::Incompatible => EditError::IncompatibleBlockContents,
            MoveError::NodeIdExhausted => EditError::Document(DocumentError::NodeIdExhausted),
        },
    ))]
    fn wrap_error(error: MoveError) -> EditError {
        match error {
            MoveError::Missing(id) => EditError::Position(PositionError::NodeNotFound(id)),
            MoveError::Incompatible => EditError::IncompatibleBlockContents,
            MoveError::NodeIdExhausted => EditError::Document(DocumentError::NodeIdExhausted),
        }
    }

    fn other(doc: &mut Document, edit: Edit, changes: &mut Vec<Change>) -> Result<(), EditError> {
        F::other(doc, edit, changes)
    }
}

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
pub struct Commands;

pub(crate) type DocumentEdits = Handler<Commands>;

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
pub(crate) struct NodesOnly;

pub(crate) type ProjectionEdits = Handler<NodesOnly>;

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
impl Fallback for NodesOnly {
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures r == Err(EditError::IncompatibleBlockContents),
            *final(_doc) == *old(_doc), *final(_changes) == *old(_changes),
    ))]
    fn other(_doc: &mut Document, _edit: Edit, _changes: &mut Vec<Change>) -> Result<(), EditError> {
        Err(EditError::IncompatibleBlockContents)
    }
}
