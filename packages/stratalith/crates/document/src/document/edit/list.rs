use super::{Document, DocumentError, EditError, HashMap, NodeId, NodeKind, PositionError, kind};

impl Document {
    /// Joins consecutive sibling bullet lists, retaining item IDs and order.
    /// Maps removed list IDs to the surviving list for whole-block selections.
    pub fn merge_adjacent_bullet_lists(&mut self) -> HashMap<NodeId, NodeId> {
        let bullet = |id| {
            matches!(
                self.live(id).kind,
                NodeKind::List(kind::List {
                    kind: crate::ListKind::Bullet,
                    ..
                })
            )
        };
        let parents: Vec<_> = std::iter::once(None)
            .chain(self.walk().map(|node| Some(node.id())))
            .filter(|&parent| {
                self.siblings(parent)
                    .windows(2)
                    .any(|pair| bullet(pair[0]) && bullet(pair[1]))
            })
            .collect();

        let mut merged = HashMap::new();
        for parent in parents {
            let mut first = None;
            for id in self.siblings(parent).to_vec() {
                let NodeKind::List(kind::List {
                    kind: crate::ListKind::Bullet,
                    tight,
                }) = self.live(id).kind
                else {
                    first = None;
                    continue;
                };
                let Some(target) = first else {
                    first = Some(id);
                    continue;
                };
                // Preserve paragraph spacing if any of the lists was loose.
                if let NodeKind::List(list) = &mut self.live_mut(target).kind {
                    list.tight &= tight;
                }
                self.move_suffix(id, 0, target);
                self.arena.remove(id).expect("sibling list is live");
                merged.insert(id, target);
            }
            self.siblings_mut(parent)
                .retain(|id| !merged.contains_key(id));
        }
        merged
    }

    pub(super) fn indent_item(&mut self, item: NodeId) -> Result<(), EditError> {
        let list = self.item_list(item)?;
        let previous = self
            .surrounding_siblings(item)
            .0
            .last()
            .copied()
            .ok_or(EditError::CannotMoveListItem(item))?;
        let nested = self.nested_list(previous, list)?;
        self.move_item(item, list, nested, self.live(nested).children.len());
        if let Some(index) = self
            .live(item)
            .children
            .iter()
            .position(|&child| matches!(self.live(child).kind, NodeKind::List(_)))
        {
            let child_list = self.live(item).children[index];
            // Keep the child list and everything after it at their original depth.
            self.move_suffix(item, index, previous);
            if self.live(child_list).kind == self.live(nested).kind {
                self.move_suffix(child_list, 0, nested);
                self.remove_node(child_list)
                    .expect("the empty list is live");
            }
        }
        Ok(())
    }

    pub(super) fn outdent_item(&mut self, item: NodeId) -> Result<(), EditError> {
        let list = self.item_list(item)?;
        let parent_item = self
            .live(list)
            .parent
            .ok_or(EditError::CannotMoveListItem(item))?;
        let outer = self.item_list(parent_item)?;
        // Keep content after the lifted item after it in document order.
        let tail = self.index_of(item) + 1;
        if tail < self.live(list).children.len() {
            let nested = self.nested_list(item, list)?;
            self.move_suffix(list, tail, nested);
        }
        self.move_suffix(parent_item, self.index_of(list) + 1, item);
        self.move_item(item, list, outer, self.index_of(parent_item) + 1);
        if self.live(list).children.is_empty() {
            self.remove_node(list).expect("the empty list is live");
        }
        Ok(())
    }

    pub(super) fn split_list_item_before(&mut self, child: NodeId) -> Result<NodeId, EditError> {
        let item = self
            .node(child)
            .and_then(|n| n.parent())
            .ok_or(EditError::CannotMoveListItem(child))?;
        self.item_list(item)?;
        let next = self.sibling_block(item, true, kind::ListItem.into())?;
        self.move_suffix(item, self.index_of(child), next);
        Ok(next)
    }

    pub(super) fn join_list_item(
        &mut self,
        item: NodeId,
        depth: usize,
    ) -> Result<super::Change, EditError> {
        self.item_list(item)?;
        let missing = EditError::CannotMoveListItem(item);
        let Some(&previous) = self.surrounding_siblings(item).0.last() else {
            return Err(missing);
        };
        let (Some(&left), Some(&right)) = (
            self.live(previous).children.last(),
            self.live(item).children.first(),
        ) else {
            return Err(missing);
        };
        self.require_inline_block(left)?;
        self.require_paragraph(right)?;
        let offset = super::TextBlock::new(self, left)?.cursor_len();
        self.rejoin_inlines(left, right, depth)?;
        self.join_contents(left, right);
        self.normalize(left);
        self.move_suffix(item, 0, previous);
        self.remove_node(item)?;
        Ok(super::Change::Join {
            left,
            right,
            offset,
        })
    }

    pub(super) fn unwrap_list_item(&mut self, item: NodeId) -> Result<(), EditError> {
        self.item_list(item)?;
        self.lift(item)?;
        // The item is now between the two halves of its former list. Unwrap
        // its blocks in order, including any nested list following the caret.
        let parent = self.live(item).parent;
        let index = self.index_of(item);
        for child in self.live(item).children.clone().into_iter().rev() {
            self.relocate(child, parent, index);
        }
        self.remove_node(item).unwrap();
        Ok(())
    }

    pub(super) fn item_list(&self, item: NodeId) -> Result<NodeId, EditError> {
        let node = self.node(item).ok_or(PositionError::NodeNotFound(item))?;
        if !node.is_kind(kind::ListItem) {
            return Err(EditError::CannotMoveListItem(item));
        }
        Ok(node.parent.expect("list items have a list parent"))
    }

    fn nested_list(&mut self, item: NodeId, list: NodeId) -> Result<NodeId, DocumentError> {
        use crate::ListKind;
        let NodeKind::List(kind::List { kind, tight }) = self.live(list).kind else {
            unreachable!("list items have a list parent")
        };
        if let Some(&last) = self.live(item).children.last()
            && let NodeKind::List(kind::List { kind: existing, .. }) = self.live(last).kind
            && std::mem::discriminant(&existing) == std::mem::discriminant(&kind)
        {
            return Ok(last);
        }
        let kind = match kind {
            ListKind::Bullet => ListKind::Bullet,
            ListKind::Ordered { .. } => ListKind::Ordered { start: 1 },
        };
        self.insert_child(
            item,
            self.live(item).children.len(),
            kind::List { kind, tight }.into(),
        )
    }

    fn move_item(&mut self, item: NodeId, from: NodeId, to: NodeId, index: usize) {
        let old_index = self.index_of(item);
        self.live_mut(from).children.remove(old_index);
        self.live_mut(item).parent = Some(to);
        self.live_mut(to).children.insert(index, item);
    }
}
