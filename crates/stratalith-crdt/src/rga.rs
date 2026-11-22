use std::collections::BTreeMap;
use std::fmt;

#[derive(Debug, Eq, PartialEq)]
pub enum RgaError<Id> {
    MissingElement(Id),
    ConflictingId(Id),
    SelfReference(Id),
}

impl<Id: fmt::Debug> fmt::Display for RgaError<Id> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::MissingElement(id) => write!(f, "missing RGA element {id:?}"),
            Self::ConflictingId(id) => write!(f, "conflicting insertion for RGA element {id:?}"),
            Self::SelfReference(id) => write!(f, "RGA element {id:?} names itself as predecessor"),
        }
    }
}

impl<Id: fmt::Debug> std::error::Error for RgaError<Id> {}

/// Operation-based Replicated Growable Array. Each insertion names a unique
/// element and its immediate predecessor (`None` at the head). Concurrent
/// siblings are visited in descending order of (Lamport counter, element ID).
/// A replica must timestamp a local insertion after all edits it has observed.
///
/// Deliver an insertion before operations that refer to it, or retry those
/// operations when it arrives. Removal leaves a tombstone in the sequence so
/// that both existing and future descendants retain their positions.
pub struct Rga<Id, T> {
    nodes: BTreeMap<Id, Node<Id, T>>,
    roots: Vec<(u64, Id)>,
}

struct Node<Id, T> {
    after: Option<Id>,
    timestamp: u64,
    value: T,
    removed: bool,
    children: Vec<(u64, Id)>,
}

impl<Id, T> Default for Rga<Id, T> {
    fn default() -> Self {
        Self {
            nodes: BTreeMap::new(),
            roots: Vec::new(),
        }
    }
}

impl<Id: Ord, T> Rga<Id, T> {
    /// Includes tombstones, which remain valid predecessors.
    ///
    /// ```
    /// use stratalith_crdt::Rga;
    ///
    /// let mut list = Rga::default();
    /// list.insert(1, None, 1, 42).unwrap();
    /// list.remove(1).unwrap();
    ///
    /// let known = list.contains(&1);
    ///
    /// assert!(known);
    /// ```
    pub fn contains(&self, id: &Id) -> bool {
        self.nodes.contains_key(id)
    }

    /// Repeated removals have the same effect as one. Returns the missing ID
    /// when the insertion has yet to arrive.
    ///
    /// ```
    /// use stratalith_crdt::Rga;
    ///
    /// let mut list = Rga::default();
    /// list.insert(1, None, 1, 42).unwrap();
    /// list.insert(2, Some(1), 2, 17).unwrap();
    ///
    /// list.remove(1).unwrap();
    ///
    /// assert_eq!(list.iter().collect::<Vec<_>>(), [(&2, &17)]);
    /// ```
    pub fn remove(&mut self, id: Id) -> Result<(), RgaError<Id>> {
        self.nodes
            .get_mut(&id)
            .ok_or(RgaError::MissingElement(id))?
            .removed = true;
        Ok(())
    }

    /// Visits live elements in sequence order, traversing removed predecessors.
    ///
    /// ```
    /// use stratalith_crdt::Rga;
    ///
    /// let mut list = Rga::default();
    /// list.insert(1, None, 1, 42).unwrap();
    /// list.insert(2, None, 1, 17).unwrap();
    ///
    /// let values: Vec<_> = list.iter().map(|(_, value)| *value).collect();
    ///
    /// assert_eq!(values, [17, 42]);
    /// ```
    pub fn iter(&self) -> impl Iterator<Item = (&Id, &T)> {
        let mut pending: Vec<_> = self.roots.iter().collect();
        std::iter::from_fn(move || {
            loop {
                let (_, id) = pending.pop()?;
                let node = &self.nodes[id];
                pending.extend(&node.children);
                if !node.removed {
                    return Some((id, &node.value));
                }
            }
        })
    }
}

impl<Id: Ord + Clone, T: Eq> Rga<Id, T> {
    /// Replaying an insertion requires the same predecessor, timestamp, and
    /// value, including after removal. Errors leave the sequence unchanged.
    ///
    /// ```
    /// use stratalith_crdt::Rga;
    ///
    /// let mut list = Rga::default();
    /// list.insert("a", None, 1, 42).unwrap();
    ///
    /// list.insert("b", Some("a"), 2, 17).unwrap();
    ///
    /// assert_eq!(list.iter().map(|(_, v)| *v).collect::<Vec<_>>(), [42, 17]);
    /// ```
    pub fn insert(
        &mut self,
        id: Id,
        after: Option<Id>,
        timestamp: u64,
        value: T,
    ) -> Result<(), RgaError<Id>> {
        if let Some(node) = self.nodes.get(&id) {
            return if node.after == after && node.timestamp == timestamp && node.value == value {
                Ok(())
            } else {
                Err(RgaError::ConflictingId(id))
            };
        }
        if after.as_ref() == Some(&id) {
            return Err(RgaError::SelfReference(id));
        }
        let siblings = match &after {
            Some(parent) => {
                let node = self
                    .nodes
                    .get_mut(parent)
                    .ok_or_else(|| RgaError::MissingElement(parent.clone()))?;
                &mut node.children
            }
            None => &mut self.roots,
        };
        let sibling = (timestamp, id.clone());
        let index = siblings.partition_point(|other| other < &sibling);
        siblings.insert(index, sibling);
        self.nodes.insert(
            id,
            Node {
                after,
                timestamp,
                value,
                removed: false,
                children: Vec::new(),
            },
        );
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn concurrent_insertions_converge_and_keep_their_descendants_together() {
        let a = (1, None, 2, 10);
        let b = (2, None, 2, 20);
        let tail = (3, Some(1), 2, 30);
        let head = (0, None, 3, 40);
        for delivery in [[a, tail, b, head], [head, b, a, tail], [b, a, head, tail]] {
            let mut list = Rga::default();

            for (id, after, timestamp, value) in delivery {
                list.insert(id, after, timestamp, value).unwrap();
            }

            assert_eq!(
                list.iter().map(|(_, v)| *v).collect::<Vec<_>>(),
                [40, 20, 10, 30]
            );
        }
    }

    #[test]
    fn tombstones_accept_late_children_and_identical_replays() {
        let mut list = Rga::default();
        list.insert(1, None, 1, 'a').unwrap();

        list.remove(1).unwrap();
        list.insert(1, None, 1, 'a').unwrap();
        list.insert(2, Some(1), 2, 'b').unwrap();
        list.remove(1).unwrap();

        assert!(list.contains(&1));
        assert_eq!(list.iter().collect::<Vec<_>>(), [(&2, &'b')]);
    }

    #[test]
    fn missing_dependencies_can_be_retried() {
        let mut list = Rga::default();

        let insertion = list.insert(2, Some(1), 2, 'b');
        let removal = list.remove(2);
        list.insert(1, None, 1, 'a').unwrap();
        list.insert(2, Some(1), 2, 'b').unwrap();
        list.remove(2).unwrap();

        assert_eq!(insertion, Err(RgaError::MissingElement(1)));
        assert_eq!(removal, Err(RgaError::MissingElement(2)));
        assert_eq!(list.iter().collect::<Vec<_>>(), [(&1, &'a')]);
    }

    #[test]
    fn conflicting_identity_preserves_the_original_insertion() {
        for (after, timestamp, value) in [(None, 1, 'b'), (None, 2, 'a'), (Some(1), 1, 'a')] {
            let mut list = Rga::default();
            list.insert(1, None, 1, 'a').unwrap();

            let conflict = list.insert(1, after, timestamp, value);

            assert_eq!(conflict, Err(RgaError::ConflictingId(1)));
            assert_eq!(list.iter().collect::<Vec<_>>(), [(&1, &'a')]);
        }
    }

    #[test]
    fn a_self_reference_is_invalid_even_on_an_empty_replica() {
        let mut list = Rga::default();

        let result = list.insert(1, Some(1), 1, 'a');

        assert_eq!(result, Err(RgaError::SelfReference(1)));
        assert!(!list.contains(&1));
    }
}
