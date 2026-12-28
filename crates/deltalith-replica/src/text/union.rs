//! Runs of the union string, including hidden text. A run shares one insertion
//! and one set of deletion marks. Splitting preserves the implicit predecessor
//! links between consecutive scalars, including their concurrent sibling order.

use super::{ElementId, ElementSpan, OperationId, UndoneGroups};
use std::collections::{BTreeMap, BTreeSet};

pub(super) struct Run {
    pub(super) first: ElementId,
    pub(super) text: String,
    pub(super) len: usize,
    deletions: BTreeSet<OperationId>,
    timestamp: u64,
    children: Vec<ElementId>,
}

impl Run {
    pub(super) fn visible(&self, active: impl Fn(&OperationId) -> bool) -> bool {
        active(&self.first.insertion) && !self.deletions.iter().any(active)
    }

    pub(super) fn id_at(&self, offset: usize) -> ElementId {
        ElementId {
            character: self.first.character + offset as u32,
            ..self.first
        }
    }
}

#[derive(Default)]
pub(super) struct UnionString {
    runs: BTreeMap<ElementId, Run>,
    roots: Vec<ElementId>,
    // Document order and cumulative visible scalar offsets, including tombstones.
    order: Vec<(ElementId, usize)>,
}

impl UnionString {
    fn containing(&self, id: ElementId) -> Option<ElementId> {
        let (&key, run) = self.runs.range(..=id).next_back()?;
        (key.insertion == id.insertion && ((id.character - key.character) as usize) < run.len)
            .then_some(key)
    }

    pub(super) fn contains(&self, id: ElementId) -> bool {
        self.containing(id).is_some()
    }

    // Split before id, transferring all descendants of the old last character.
    fn split_at(&mut self, id: ElementId) {
        let Some(key) = self.containing(id) else {
            return;
        };
        if key.character == id.character {
            return;
        }
        let left = self.runs.get_mut(&key).unwrap();
        let offset = (id.character - key.character) as usize;
        let byte = left.text.char_indices().nth(offset).unwrap().0;
        let right = Run {
            first: id,
            text: left.text.split_off(byte),
            len: left.len - offset,
            children: std::mem::replace(&mut left.children, vec![id]),
            timestamp: left.timestamp,
            deletions: left.deletions.clone(),
        };
        left.len = offset;
        self.runs.insert(id, right);
    }

    fn split_after(&mut self, id: ElementId) {
        if let Some(character) = id.character.checked_add(1) {
            self.split_at(ElementId { character, ..id });
        }
    }

    pub(super) fn replace(
        &mut self,
        op: &super::TextOperation,
        after: Option<ElementId>,
        deletes: &[ElementSpan],
        text: &str,
        undone: &UndoneGroups<OperationId, (u64, OperationId)>,
    ) {
        let tail = self.order.last().map(|(key, _)| {
            let run = &self.runs[key];
            run.id_at(run.len - 1)
        });
        self.insert(op.id, op.timestamp, after, text);
        if deletes.is_empty() && after == tail {
            let mut end = self.visible_len();
            let visible = !undone.is_undone(&op.id);
            let first = ElementId {
                insertion: op.id,
                character: 0,
            };
            let last = ElementId {
                character: u32::MAX,
                ..first
            };
            for (&key, run) in self.runs.range(first..=last) {
                if visible {
                    end += run.len;
                }
                self.order.push((key, end));
            }
        } else {
            for span in deletes {
                self.delete(op.id, span);
            }
            self.index(undone);
        }
    }

    fn insert(&mut self, id: OperationId, timestamp: u64, after: Option<ElementId>, text: &str) {
        if text.is_empty() {
            return;
        }
        if let Some(anchor) = after {
            self.split_after(anchor);
        }
        let parent = after.map(|anchor| self.containing(anchor).unwrap());
        let first = ElementId {
            insertion: id,
            character: 0,
        };
        let siblings = parent.map_or(&self.roots, |key| &self.runs[&key].children);
        let order = first.sibling_order(timestamp);
        let position = siblings.partition_point(|key| {
            let run = &self.runs[key];
            run.first.sibling_order(run.timestamp) < order
        });
        let siblings = match parent {
            Some(key) => &mut self.runs.get_mut(&key).unwrap().children,
            None => &mut self.roots,
        };
        siblings.insert(position, first);
        // Bound scalar-to-byte scans and the bytes copied by an interior split.
        let mut rest = text;
        let mut start = 0;
        while !rest.is_empty() {
            let byte = rest
                .char_indices()
                .nth(1024)
                .map_or(rest.len(), |(byte, _)| byte);
            let (chunk, tail) = rest.split_at(byte);
            let len = chunk.chars().count();
            let end = start + len;
            let children = if tail.is_empty() {
                vec![]
            } else {
                vec![ElementId {
                    character: end as u32,
                    ..first
                }]
            };
            let first = ElementId {
                insertion: id,
                character: start as u32,
            };
            self.runs.insert(
                first,
                Run {
                    first,
                    len,
                    text: chunk.into(),
                    timestamp,
                    children,
                    deletions: BTreeSet::new(),
                },
            );
            start = end;
            rest = tail;
        }
    }

    fn delete(&mut self, operation: OperationId, span: &ElementSpan) {
        let first = span.first;
        self.split_at(first);
        let last = ElementId {
            character: span.last,
            ..first
        };
        self.split_after(last);
        for (_, run) in self.runs.range_mut(first..=last) {
            run.deletions.insert(operation);
        }
    }

    pub(super) fn index(&mut self, undone: &UndoneGroups<OperationId, (u64, OperationId)>) {
        self.order.clear();
        let mut end = 0;
        let mut pending = self.roots.clone();
        while let Some(key) = pending.pop() {
            let run = &self.runs[&key];
            if run.visible(|id| !undone.is_undone(id)) {
                end += run.len;
            }
            self.order.push((key, end));
            pending.extend(&run.children);
        }
    }

    pub(super) fn ordered(&self) -> impl Iterator<Item = &Run> {
        self.order.iter().map(|(key, _)| &self.runs[key])
    }

    pub(super) fn visible_len(&self) -> usize {
        self.order.last().map_or(0, |(_, end)| *end)
    }

    pub(super) fn visible_at(&self, offset: usize) -> Option<ElementId> {
        let i = self.order.partition_point(|(_, end)| *end <= offset);
        let (key, end) = *self.order.get(i)?;
        let run = &self.runs[&key];
        Some(run.id_at(offset - (end - run.len)))
    }

    pub(super) fn visible_range_of(&self, id: ElementId) -> Option<std::ops::Range<usize>> {
        let key = self.containing(id)?;
        let index = self.order.iter().position(|&(k, _)| k == key).unwrap();
        let start = index.checked_sub(1).map_or(0, |i| self.order[i].1);
        if self.order[index].1 == start {
            return Some(start..start);
        }
        let offset = start + (id.character - key.character) as usize;
        Some(offset..offset + 1)
    }

    pub(super) fn head_spans(&self, range: std::ops::Range<usize>) -> Option<Vec<ElementSpan>> {
        if range.start > range.end || range.end > self.visible_len() {
            return None;
        }
        let mut spans = Vec::new();
        if range.is_empty() {
            return Some(spans);
        }
        let index = self.order.partition_point(|(_, end)| *end <= range.start);
        let mut start = index.checked_sub(1).map_or(0, |i| self.order[i].1);
        for &(key, end) in &self.order[index..] {
            if start >= range.end {
                break;
            }
            if end > start {
                let run = &self.runs[&key];
                let from = range.start.saturating_sub(start);
                let to = end.min(range.end) - start;
                ElementSpan::push(&mut spans, run.id_at(from), run.id_at(to - 1).character);
            }
            start = end;
        }
        Some(spans)
    }
}
