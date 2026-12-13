use super::{ChangeSet, EditError, Transaction};
use crate::{
    Document, DocumentError, NodeId,
    document::{BindingError, DocumentEdits, assigned_id},
};
use std::collections::BTreeMap;
use std::ops::Deref;

/// A Document Tree and its permanent mapping from shared keys to local IDs.
///
/// A replica may hide a node and later restore it with the same shared key.
/// Only the projection owns the mutable tree. A cloned tree does not inherit
/// permission to restore previously deleted IDs.
///
/// ```
/// use stratalith_document::{builder, kind, Edit, ProjectedDocument, Transaction};
/// let doc = builder::document([builder::paragraph([])])?;
/// let id = doc.blocks()[0];
/// let mut view = ProjectedDocument::new(doc, |_| Some(7u64))?;
/// view.apply(Transaction::new([Edit::RemoveNode(id)]), |_| None)?;
/// assert!(view.node(id).is_none());
/// assert_eq!(view.assigned(&7), Some(id));
///
/// let restore = || Transaction::new([Edit::InsertNode {
///     id, parent: None, index: 0, kind: kind::Paragraph.into(),
/// }]);
/// assert!(view.apply(restore(), |_| Some(8)).is_err());
/// view.apply(restore(), |_| Some(7))?;
/// assert_eq!(view.blocks(), &[id]);
/// # Ok::<(), Box<dyn std::error::Error>>(())
/// ```
pub struct ProjectedDocument<K> {
    document: Document,
    known: BTreeMap<K, NodeId>,
}

impl<K> Deref for ProjectedDocument<K> {
    type Target = Document;

    fn deref(&self) -> &Document {
        &self.document
    }
}

impl<K: Ord + Copy> ProjectedDocument<K> {
    /// Assigns a distinct shared key to each live node of the initial document.
    /// Missing or repeated keys return [`DocumentError::NodeUnavailable`].
    pub fn new(
        document: Document,
        key: impl Fn(NodeId) -> Option<K>,
    ) -> Result<Self, DocumentError> {
        let known = document.seed_ids(key)?;
        Ok(Self { document, known })
    }

    /// Returns the original ID even while its node is hidden.
    pub fn assigned(&self, key: &K) -> Option<NodeId> {
        assigned_id(&self.known, key)
    }

    /// Applies a projection made up of node insertions, removals and text replacements.
    ///
    /// Each insertion must provide the original key for an issued ID or a new key
    /// for the next fresh ID. Reinsertions within the transaction keep that key.
    /// The callback must return a stable answer per ID for the entire batch.
    /// Keys and IDs are reserved only on success.
    /// Returns an error for other edits, unavailable IDs or invalid tree changes.
    pub fn apply(
        &mut self,
        tx: Transaction,
        key: impl Fn(NodeId) -> Option<K>,
    ) -> Result<ChangeSet, EditError> {
        let changes = self.document.project_edits::<DocumentEdits, K>(
            &mut self.known,
            tx.edits,
            key,
            |e| match e {
                BindingError::Unavailable(error) => EditError::Document(error),
                BindingError::Unsupported => EditError::IncompatibleBlockContents,
            },
        )?;
        Ok(ChangeSet(changes))
    }
}
