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

    pub(super) fn move_list_item(
        &mut self,
        item: NodeId,
        list: NodeId,
        gap: usize,
    ) -> Result<(), EditError> {
        let source = self.item_list(item)?;
        self.validate_node_placement(Some(list), gap, self.live(item).kind())?;
        if self
            .find_ancestor_or_self(list, |node| node.id() == item)
            .is_ok()
        {
            return Err(EditError::CannotMoveListItem(item));
        }

        let index = gap - usize::from(source == list && self.index_of(item) < gap);
        // Keep the blank lines that separate blocks within a loose item. Without
        // them, a paragraph can absorb the following paragraph or list marker.
        if source != list
            && self.live(item).children.len() > 1
            && matches!(
                self.live(source).kind,
                NodeKind::List(kind::List { tight: false, .. })
            )
            && let NodeKind::List(target) = &mut self.live_mut(list).kind
        {
            target.tight = false;
        }
        self.move_item(item, source, list, index);
        if self.live(source).children.is_empty() {
            let parent = self.live(source).parent;
            self.remove_node(source)?;
            if let Some(container) = parent
                && self.live(container).children.is_empty()
            {
                // Keep an editable line in an emptied quote, callout or parent item.
                self.insert_child(container, 0, kind::Paragraph.into())?;
            }
        }
        Ok(())
    }

    pub(super) fn move_list_item_to_root(
        &mut self,
        item: NodeId,
        gap: usize,
    ) -> Result<(), EditError> {
        let source = self.item_list(item)?;
        self.validate_node_placement(None, gap, self.live(source).kind())?;
        // Keep the trailing caret at the end of the document.
        let gap = match self.blocks() {
            [.., tail]
                if gap == self.blocks().len()
                    && self.live(*tail).is_kind(kind::Paragraph)
                    && self.live(*tail).children.is_empty() =>
            {
                gap - 1
            }
            _ => gap,
        };
        let style = self.new_list_like(source);
        let (before, after) = self.blocks().split_at(gap);
        if let Some(&previous) = before.last()
            && self.matches_list(previous, style.kind)
        {
            return self.move_list_item(item, previous, self.live(previous).children.len());
        }
        if let Some(&next) = after.first()
            && self.matches_list(next, style.kind)
        {
            return self.move_list_item(item, next, 0);
        }
        if self.live(source).parent.is_none() && self.live(source).children.len() == 1 {
            // The whole list is moving. Keep its identity and starting number.
            self.relocate(source, None, gap - usize::from(self.index_of(source) < gap));
            return Ok(());
        }
        let target = self.insert_top_level_block(gap, style)?;
        self.move_list_item(item, target, 0)
    }

    pub(super) fn nest_list_item(&mut self, item: NodeId, parent: NodeId) -> Result<(), EditError> {
        let source = self.item_list(item)?;
        self.item_list(parent)?;
        let nested = self.nested_list(parent, source)?;
        self.move_list_item(item, nested, self.live(nested).children.len())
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

    fn matches_list(&self, id: NodeId, kind: crate::ListKind) -> bool {
        matches!(&self.live(id).kind, NodeKind::List(list)
            if std::mem::discriminant(&list.kind) == std::mem::discriminant(&kind))
    }

    fn new_list_like(&self, list: NodeId) -> kind::List {
        use crate::ListKind;
        let NodeKind::List(kind::List { kind, tight }) = self.live(list).kind else {
            unreachable!("list items have a list parent")
        };
        let kind = match kind {
            ListKind::Bullet => ListKind::Bullet,
            ListKind::Ordered { .. } => ListKind::Ordered { start: 1 },
        };
        kind::List { kind, tight }
    }

    fn nested_list(&mut self, item: NodeId, list: NodeId) -> Result<NodeId, DocumentError> {
        let style = self.new_list_like(list);
        if let Some(&last) = self.live(item).children.last()
            && self.matches_list(last, style.kind)
        {
            return Ok(last);
        }
        self.insert_child(item, self.live(item).children.len(), style.into())
    }

    fn move_item(&mut self, item: NodeId, from: NodeId, to: NodeId, index: usize) {
        let old_index = self.index_of(item);
        self.live_mut(from).children.remove(old_index);
        self.live_mut(item).parent = Some(to);
        self.live_mut(to).children.insert(index, item);
    }
}

#[cfg(test)]
mod tests {
    use crate::{
        Edit, EditError, ListKind, Transaction,
        builder::{block, document, paragraph, text},
        kind,
    };

    const BULLETS: kind::List = kind::List {
        kind: ListKind::Bullet,
        tight: true,
    };

    #[test]
    fn moving_an_item_between_paragraphs_keeps_its_descendants() {
        let mut item = None;
        let mut nested = None;
        let child = block(kind::ListItem, [paragraph([text("child")])]);
        let parent = block(
            kind::ListItem,
            [
                paragraph([text("parent")]),
                block(BULLETS, [child]).capture(&mut nested),
            ],
        )
        .capture(&mut item);
        let other = block(kind::ListItem, [paragraph([text("other")])]);
        let doc = document([
            block(BULLETS, [parent, other]),
            paragraph([text("before")]),
            paragraph([text("after")]),
        ])
        .unwrap();
        let item = item.unwrap();
        let edit = Edit::MoveListItemToRoot { item, gap: 2 };

        let (moved, _) = Transaction::new([edit]).stage(&doc).unwrap();

        let list = moved.blocks()[2];
        assert_eq!(
            moved.blocks(),
            &[doc.blocks()[0], doc.blocks()[1], list, doc.blocks()[2]]
        );
        assert_eq!(moved.node(doc.blocks()[0]).unwrap().children().len(), 1);
        assert!(moved.node(list).unwrap().is_kind(BULLETS));
        assert_eq!(moved.node(list).unwrap().children(), &[item]);
        assert_eq!(moved.node(item).unwrap().children()[1], nested.unwrap());
    }

    #[test]
    fn moving_a_single_numbered_item_past_a_paragraph_preserves_the_list_id() {
        let mut item = None;
        let number = kind::List {
            kind: ListKind::Ordered { start: 7 },
            tight: true,
        };
        let first = block(kind::ListItem, [paragraph([text("seventh")])]).capture(&mut item);
        let doc = document([block(number, [first]), paragraph([text("after")])]).unwrap();
        let edit = Edit::MoveListItemToRoot {
            item: item.unwrap(),
            gap: 2,
        };

        let (moved, _) = Transaction::new([edit]).stage(&doc).unwrap();

        assert_eq!(moved.blocks(), &[doc.blocks()[1], doc.blocks()[0]]);
        let list = moved.node(moved.blocks()[1]).unwrap();
        assert_eq!(list.kind(), doc.node(doc.blocks()[0]).unwrap().kind());
        assert_eq!(list.children(), &[item.unwrap()]);
    }

    #[test]
    fn dropping_after_the_caret_reorders_the_list_and_keeps_the_caret_at_eof() {
        let mut item = None;
        let first = block(kind::ListItem, [paragraph([text("one")])]).capture(&mut item);
        let last = block(kind::ListItem, [paragraph([text("two")])]);
        let doc = document([block(BULLETS, [first, last]), paragraph([])]).unwrap();
        let item = item.unwrap();
        let edit = Edit::MoveListItemToRoot { item, gap: 2 };

        let (moved, _) = Transaction::new([edit]).stage(&doc).unwrap();

        assert_eq!(moved.blocks(), doc.blocks());
        assert_eq!(moved.node(doc.blocks()[0]).unwrap().children()[1], item);
    }

    #[test]
    fn rejects_an_out_of_bounds_root_gap_before_moving_an_item() {
        let mut item = None;
        let first = block(kind::ListItem, [paragraph([text("first")])]).capture(&mut item);
        let doc = document([block(BULLETS, [first])]).unwrap();
        let edit = Edit::MoveListItemToRoot {
            item: item.unwrap(),
            gap: 2,
        };

        let result = Transaction::new([edit]).stage(&doc);

        assert!(matches!(
            result,
            Err(EditError::Document(crate::DocumentError::InvalidIndex {
                index: 2,
                len: 1
            }))
        ));
    }

    #[test]
    fn nesting_creates_a_list_and_keeps_the_moved_subtree() {
        let mut parent_id = None;
        let mut item_id = None;
        let mut child_id = None;
        let parent = block(kind::ListItem, [paragraph([text("parent")])]).capture(&mut parent_id);
        let child = block(kind::ListItem, [paragraph([text("child")])]).capture(&mut child_id);
        let item = block(
            kind::ListItem,
            [paragraph([text("item")]), block(BULLETS, [child])],
        )
        .capture(&mut item_id);
        let doc = document([block(BULLETS, [parent, item])]).unwrap();
        let item = item_id.unwrap();
        let parent = parent_id.unwrap();
        let edit = Edit::NestListItem { item, parent };

        let (moved, _) = Transaction::new([edit]).stage(&doc).unwrap();

        let nested = moved.node(parent).unwrap().children()[1];
        assert_eq!(moved.node(nested).unwrap().children(), &[item]);
        let children = moved.node(item).unwrap().children()[1];
        assert_eq!(
            moved.node(children).unwrap().children(),
            &[child_id.unwrap()]
        );
    }

    #[test]
    fn nesting_under_a_descendant_is_rejected() {
        let mut item_id = None;
        let mut child_id = None;
        let child = block(kind::ListItem, [paragraph([text("child")])]).capture(&mut child_id);
        let item = block(
            kind::ListItem,
            [paragraph([text("item")]), block(BULLETS, [child])],
        )
        .capture(&mut item_id);
        let doc = document([block(BULLETS, [item])]).unwrap();
        let item = item_id.unwrap();
        let edit = Edit::NestListItem {
            item,
            parent: child_id.unwrap(),
        };

        let result = Transaction::new([edit]).stage(&doc);

        assert!(matches!(result, Err(EditError::CannotMoveListItem(id)) if id == item));
    }

    #[test]
    fn moving_an_item_into_its_descendant_is_rejected() {
        let mut parent = None;
        let mut nested = None;
        let child = block(kind::ListItem, [paragraph([text("child")])]);
        let item = block(
            kind::ListItem,
            [
                paragraph([text("parent")]),
                block(BULLETS, [child]).capture(&mut nested),
            ],
        )
        .capture(&mut parent);
        let doc = document([block(BULLETS, [item])]).unwrap();
        let item = parent.unwrap();
        let edit = Edit::MoveListItem {
            item,
            list: nested.unwrap(),
            gap: 0,
        };

        let result = Transaction::new([edit]).stage(&doc);

        assert!(matches!(result, Err(EditError::CannotMoveListItem(id)) if id == item));
    }

    #[test]
    fn moving_the_only_child_preserves_ids_and_removes_the_empty_list() {
        let mut nested = None;
        let mut child = None;
        let item = block(kind::ListItem, [paragraph([text("child")])]).capture(&mut child);
        let parent = block(
            kind::ListItem,
            [
                paragraph([text("parent")]),
                block(BULLETS, [item]).capture(&mut nested),
            ],
        );
        let doc = document([block(BULLETS, [parent])]).unwrap();
        let list = doc.blocks()[0];
        let item = child.unwrap();
        let edit = Edit::MoveListItem { item, list, gap: 1 };

        let (moved, _) = Transaction::new([edit]).stage(&doc).unwrap();

        assert_eq!(moved.node(list).unwrap().children()[1], item);
        assert_eq!(moved.node(item).unwrap().parent(), Some(list));
        assert!(moved.node(nested.unwrap()).is_none());
    }
}
