use super::{ChangeSet, Edit, EditError, Transaction};
use crate::{Document, DocumentError, NodeId};
use std::collections::HashMap;
use std::hash::Hash;

/// A replica's document and its persistent shared key to local ID assignments.
/// Hiding a node keeps its assignment so Undo can restore it under the same key.
#[derive(Clone)]
pub struct ProjectedDocument<K> {
    document: Document,
    assigned: HashMap<K, NodeId>,
}

impl<K> std::ops::Deref for ProjectedDocument<K> {
    type Target = Document;

    fn deref(&self) -> &Document {
        &self.document
    }
}

impl<K: Eq + Hash> ProjectedDocument<K> {
    /// Start a session with one distinct shared key per live node.
    /// Missing or duplicate keys leave the corresponding ID unavailable.
    pub fn new(
        document: Document,
        key: impl Fn(NodeId) -> Option<K>,
    ) -> Result<Self, DocumentError> {
        let mut assigned = HashMap::new();
        for node in document.walk() {
            let id = node.id();
            let key = key(id).ok_or(DocumentError::NodeUnavailable(id))?;
            if assigned.insert(key, id).is_some() {
                return Err(DocumentError::NodeUnavailable(id));
            }
        }
        Ok(Self { document, assigned })
    }

    /// Look up the original local ID, even while the node is hidden.
    pub fn assigned(&self, key: &K) -> Option<NodeId> {
        self.assigned.get(key).copied()
    }

    /// Apply structural edits and text replacements atomically. Each insertion
    /// must use the key's original ID or the next fresh ID for a new key.
    pub fn apply(
        &mut self,
        transaction: Transaction,
        key: impl Fn(NodeId) -> Option<K>,
    ) -> Result<ChangeSet, EditError> {
        if matches!(transaction.edits.as_slice(), [Edit::ReplaceNodeText { .. }]) {
            return transaction.apply(&mut self.document, None);
        }
        let mut fresh = self.document.unissued_node_ids();
        let mut pending = HashMap::new();
        for edit in &transaction.edits {
            let id = match *edit {
                Edit::InsertNode { id, .. } => id,
                Edit::RemoveNode(_) | Edit::ReplaceNodeText { .. } => continue,
                _ => return Err(EditError::IncompatibleBlockContents),
            };
            let key = key(id).ok_or(DocumentError::NodeUnavailable(id))?;
            let expected = self.assigned.get(&key).or_else(|| pending.get(&key));
            if let Some(&known) = expected {
                if known != id {
                    return Err(DocumentError::NodeUnavailable(id).into());
                }
            } else {
                if fresh.next() != Some(id) {
                    return Err(DocumentError::NodeUnavailable(id).into());
                }
                pending.insert(key, id);
            }
        }
        let (document, changes) = transaction.stage_checked(&self.document)?;
        self.document = document;
        self.assigned.extend(pending);
        Ok(changes)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        builder::{document, paragraph},
        kind,
    };

    #[test]
    fn only_the_original_key_can_restore_a_hidden_node() {
        let doc = document([paragraph([])]).unwrap();
        let root = doc.blocks()[0];
        let mut projected = ProjectedDocument::new(doc, |_| Some("old")).unwrap();
        projected
            .apply(Transaction::new([Edit::RemoveNode(root)]), |_| None)
            .unwrap();
        let fresh = projected.unissued_node_ids().next().unwrap();
        let insert = |id, index| {
            Transaction::new([Edit::InsertNode {
                id,
                parent: None,
                index,
                kind: kind::Paragraph.into(),
            }])
        };
        assert!(projected.apply(insert(root, 0), |_| Some("new")).is_err());
        assert!(projected.apply(insert(fresh, 0), |_| Some("old")).is_err());
        assert!(projected.apply(insert(fresh, 1), |_| Some("new")).is_err());
        assert_eq!(projected.assigned(&"old"), Some(root));
        assert_eq!(projected.assigned(&"new"), None);
        assert_eq!(projected.unissued_node_ids().next(), Some(fresh));
        projected.apply(insert(root, 0), |_| Some("old")).unwrap();
        projected.apply(insert(fresh, 1), |_| Some("new")).unwrap();
        assert_eq!(projected.blocks(), &[root, fresh]);
    }
}
