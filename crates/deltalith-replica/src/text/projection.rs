//! The document log checks operation IDs and retries. This projection needs
//! only the union string and the most recent undo register for each target.
use super::{
    ApplyError, ElementId, OperationId, TextEdit, TextOperation, TextProjection, TextState,
};

/// Builds one visible offset index after all the archived edits have arrived.
/// A failed load must be discarded.
#[derive(Default)]
pub struct TextLoader {
    state: TextState,
}

impl TextLoader {
    /// Consume one entry of an already deduplicated causal log. The source
    /// can release the entry immediately after this call.
    ///
    /// ```
    /// use deltalith_replica::text::{TextLoader, TextOperation, TextEdit, OperationId};
    /// let mut loader = TextLoader::default();
    /// let id = OperationId { writer: [1; 16], sequence: 1, operation: 0 };
    /// let edit = TextEdit::Replace { insert_after: None, deletes: vec![], text: "a".into() };
    ///
    /// loader.push(&TextOperation { id, timestamp: 1, edit }).unwrap();
    ///
    /// assert_eq!(loader.finish().text(), "a");
    /// ```
    pub fn push(&mut self, operation: &TextOperation) -> Result<(), ApplyError> {
        match &operation.edit {
            TextEdit::Replace {
                insert_after,
                deletes,
                text,
            } => {
                self.state.check_insertion(operation.id, &operation.edit)?;
                self.state
                    .union
                    .load_runs(operation, *insert_after, deletes, text);
                Ok(())
            }
            TextEdit::SetUndone { .. } => {
                operation.update_undo_groups(&mut self.state.undone_groups)
            }
        }
    }

    /// Finalize sibling order and visible offsets once for the entire archive.
    ///
    /// ```
    /// use deltalith_replica::text::TextLoader;
    /// let loader = TextLoader::default();
    ///
    /// let projection = loader.finish();
    ///
    /// assert!(projection.text().is_empty());
    /// ```
    pub fn finish(mut self) -> TextProjection {
        self.state.union.finish_load(&self.state.undone_groups);
        TextProjection {
            state: self.state,
            history: (),
        }
    }
}

impl TextState {
    fn inserted(&self, id: &OperationId) -> bool {
        self.union.contains(ElementId {
            insertion: *id,
            character: 0,
        })
    }

    fn check_insertion(&self, id: OperationId, edit: &TextEdit) -> Result<(), ApplyError> {
        let TextEdit::Replace {
            insert_after,
            deletes,
            text,
        } = edit
        else {
            return Err(ApplyError::ConflictingOperation(id));
        };
        if self.inserted(&id) {
            return Err(ApplyError::ConflictingOperation(id));
        }
        self.validate_replace(id, *insert_after, deletes, text, |id| self.inserted(id))
    }
}

impl TextProjection {
    /// Check a replacement against the observed elements before applying
    /// any leaf of a multi-node document patch.
    ///
    /// ```
    /// use deltalith_replica::text::{TextLoader, OperationId};
    /// let text = TextLoader::default().finish();
    /// let id = OperationId { writer: [1; 16], sequence: 1, operation: 0 };
    /// let edit = text.prepare_replace(0..0, "hello".into()).unwrap();
    ///
    /// let valid = text.validate_insertion(id, &edit);
    ///
    /// assert_eq!(valid, Ok(()));
    /// ```
    pub fn validate_insertion(&self, id: OperationId, edit: &TextEdit) -> Result<(), ApplyError> {
        self.state.check_insertion(id, edit)
    }

    /// Project an entry after the surrounding log has ruled out retries
    /// and conflicting IDs. The projection retains no second operation log.
    ///
    /// ```
    /// use deltalith_replica::text::{TextLoader, OperationId, TextOperation};
    /// let mut text = TextLoader::default().finish();
    /// let id = OperationId { writer: [1; 16], sequence: 1, operation: 0 };
    /// let edit = text.prepare_replace(0..0, "hi".into()).unwrap();
    ///
    /// text.apply_entry(&TextOperation { id, timestamp: 1, edit }).unwrap();
    ///
    /// assert_eq!(text.text(), "hi");
    /// ```
    pub fn apply_entry(&mut self, operation: &TextOperation) -> Result<(), ApplyError> {
        if self.state.inserted(&operation.id) {
            return Err(ApplyError::ConflictingOperation(operation.id));
        }
        self.state.apply(operation, |_| false)
    }
}
