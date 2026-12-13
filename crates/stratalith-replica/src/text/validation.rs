use super::{ApplyError, OperationId, TextEdit, TextReplica, admission};
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
verus! {
pub closed spec fn initial(id: OperationId, edit: TextEdit) -> Result<(), ApplyError> {
    match edit {
        TextEdit::Replace { insert_after, deletes, text } =>
            match admission::decision(id, insert_after, deletes@, text@.len(), |_| false, |_| false) {
                Ok(_) => Ok(()),
                Err(e) => Err(e),
            },
        TextEdit::SetUndone { .. } => Err(ApplyError::ConflictingOperation(id)),
    }
}
}

#[cfg_attr(verus_keep_ghost, vstd::prelude::verus_verify)]
impl TextReplica {
    /// Checks a replacement against an empty replica without recording it.
    ///
    /// There are no elements to delete or use as an insertion anchor.
    /// An empty insertion ignores its anchor.
    ///
    /// # Errors
    ///
    /// Returns [`ApplyError::ConflictingOperation`] for undo or redo updates.
    /// For replacements, checks the scalar index limit, the insertion anchor
    /// and the deletion spans in that order, returning the first error.
    ///
    /// # Examples
    ///
    /// ```
    /// use stratalith_replica::text::{ApplyError, ElementId, OperationId, TextEdit, TextReplica};
    /// let id = OperationId { writer: [1; 16], sequence: 1, operation: 0 };
    /// let anchor = ElementId { insertion: id, character: 0 };
    /// let edit = |text: &str| TextEdit::Replace {
    ///     insert_after: Some(anchor), deletes: vec![], text: text.into(),
    /// };
    ///
    /// assert_eq!(TextReplica::validate_initial(id, &edit("")), Ok(()));
    /// assert_eq!(TextReplica::validate_initial(id, &edit("猫")),
    ///     Err(ApplyError::InvalidElement(anchor)));
    /// ```
    #[cfg_attr(verus_keep_ghost, verus_spec(r =>
        ensures
            r == initial(id, *edit),
            r.is_ok() == match *edit {
                TextEdit::Replace { insert_after, deletes, text } =>
                    deletes@.len() == 0 && text@.len() <= u32::MAX as int + 1
                    && (insert_after.is_none() || text@.len() == 0),
                TextEdit::SetUndone { .. } => false,
            },
    ))]
    pub fn validate_initial(id: OperationId, edit: &TextEdit) -> Result<(), ApplyError> {
        match edit {
            TextEdit::Replace { insert_after, deletes, text } => {
                admission::initial(id, *insert_after, deletes, text)
            }
            TextEdit::SetUndone { .. } => Err(ApplyError::ConflictingOperation(id)),
        }
    }
}
