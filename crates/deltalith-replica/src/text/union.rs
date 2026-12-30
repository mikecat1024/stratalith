//! Runs of the union string, including hidden text. A run shares one insertion
//! and one set of deletion marks. Splitting preserves the implicit predecessor
//! links between consecutive scalars, including their concurrent sibling order.

use super::{ElementId, ElementSpan, OperationId, UndoneGroups};
use std::collections::BTreeMap;

// Most insertions have one successor. Only genuine forks allocate a list.
#[derive(Default)]
enum Children {
    #[default]
    Empty,
    One(usize),
    Many(Vec<usize>),
}

impl Children {
    fn slots(&self) -> &[usize] {
        match self {
            Self::Empty => &[],
            Self::One(slot) => std::slice::from_ref(slot),
            Self::Many(slots) => slots,
        }
    }

    fn insert(&mut self, index: usize, slot: usize) {
        match self {
            Self::Empty => *self = Self::One(slot),
            Self::One(previous) if index == 0 => *self = Self::Many(vec![slot, *previous]),
            Self::One(previous) => *self = Self::Many(vec![*previous, slot]),
            Self::Many(slots) => slots.insert(index, slot),
        }
    }
}

pub(super) struct Run {
    pub(super) first: ElementId,
    pub(super) text: String,
    pub(super) len: usize,
    deletions: Vec<OperationId>,
    timestamp: u64,
    children: Children,
    order_index: usize,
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
    // Run slots survive splits. Only the lookup from a wire ID needs a
    // tree. Traversal and cursor resolution follow dense local indices.
    runs: Vec<Run>,
    by_id: BTreeMap<ElementId, usize>,
    roots: Children,
    // Document order and cumulative visible scalar offsets, including tombstones.
    order: Vec<(usize, usize)>,
}

impl UnionString {
    fn containing(&self, id: ElementId) -> Option<usize> {
        let (&key, &slot) = self.by_id.range(..=id).next_back()?;
        (key.insertion == id.insertion
            && ((id.character - key.character) as usize) < self.runs[slot].len)
            .then_some(slot)
    }

    pub(super) fn contains(&self, id: ElementId) -> bool {
        self.containing(id).is_some()
    }

    // Split before id, transferring all descendants of the old last character.
    fn split_at(&mut self, id: ElementId) {
        let Some(key) = self.containing(id) else {
            return;
        };
        let next = self.runs.len();
        let left = &mut self.runs[key];
        let offset = (id.character - left.first.character) as usize;
        if offset == 0 {
            return;
        }
        let byte = left.text.char_indices().nth(offset).unwrap().0;
        let right = Run {
            first: id,
            text: left.text.split_off(byte),
            len: left.len - offset,
            children: std::mem::replace(&mut left.children, Children::One(next)),
            order_index: 0,
            timestamp: left.timestamp,
            deletions: left.deletions.clone(),
        };
        left.len = offset;
        self.by_id.insert(id, next);
        self.runs.push(right);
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
            let run = &self.runs[*key];
            run.id_at(run.len - 1)
        });
        let start = self.runs.len();
        self.insert(op.id, op.timestamp, after, text, false);
        if deletes.is_empty() && after == tail {
            let mut end = self.visible_len();
            let visible = !undone.is_undone(&op.id);
            for key in start..self.runs.len() {
                let run = &mut self.runs[key];
                run.order_index = self.order.len();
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

    // Reconstruct run boundaries as each causal edit arrives. Postpone
    // ordering siblings and building visible offsets until the final page.
    pub(super) fn load_runs(
        &mut self,
        op: &super::TextOperation,
        after: Option<ElementId>,
        deletes: &[ElementSpan],
        text: &str,
    ) {
        self.insert(op.id, op.timestamp, after, text, true);
        for span in deletes {
            self.delete(op.id, span);
        }
    }

    pub(super) fn finish_load(&mut self, undone: &UndoneGroups<OperationId, (u64, OperationId)>) {
        let sort = |runs: &[Run], children: &mut Children| {
            if let Children::Many(indices) = children {
                indices.sort_unstable_by_key(|&index| {
                    let run = &runs[index];
                    run.first.sibling_order(run.timestamp)
                });
            }
        };
        sort(&self.runs, &mut self.roots);
        for key in 0..self.runs.len() {
            if matches!(self.runs[key].children, Children::Many(_)) {
                let mut children = std::mem::take(&mut self.runs[key].children);
                sort(&self.runs, &mut children);
                self.runs[key].children = children;
            }
        }
        self.index(undone);
    }

    fn insert(
        &mut self,
        id: OperationId,
        timestamp: u64,
        after: Option<ElementId>,
        text: &str,
        restoring: bool,
    ) {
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
        let siblings = parent
            .map_or(&self.roots, |key| &self.runs[key].children)
            .slots();
        let order = first.sibling_order(timestamp);
        let position = if restoring {
            siblings.len()
        } else {
            siblings.partition_point(|&key| {
                let run = &self.runs[key];
                run.first.sibling_order(run.timestamp) < order
            })
        };
        let slot = self.runs.len();
        let siblings = match parent {
            Some(key) => &mut self.runs[key].children,
            None => &mut self.roots,
        };
        siblings.insert(position, slot);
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
            let slot = self.runs.len();
            let children = if tail.is_empty() {
                Children::Empty
            } else {
                Children::One(slot + 1)
            };
            let first = ElementId {
                insertion: id,
                character: start as u32,
            };
            self.by_id.insert(first, slot);
            self.runs.push(Run {
                first,
                len,
                text: chunk.into(),
                timestamp,
                children,
                deletions: Vec::new(),
                order_index: 0,
            });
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
        for &slot in self.by_id.range(first..=last).map(|(_, slot)| slot) {
            let marks = &mut self.runs[slot].deletions;
            // An operation is applied once. Only overlapping spans of this
            // same operation can repeat its ID, always as the final mark.
            if marks.is_empty() {
                *marks = vec![operation];
            } else if marks.last() != Some(&operation) {
                marks.push(operation);
            }
        }
    }

    pub(super) fn index(&mut self, undone: &UndoneGroups<OperationId, (u64, OperationId)>) {
        self.order.clear();
        let mut end = 0;
        let mut pending = self.roots.slots().to_vec();
        while let Some(key) = pending.pop() {
            let run = &mut self.runs[key];
            run.order_index = self.order.len();
            if run.visible(|id| !undone.is_undone(id)) {
                end += run.len;
            }
            self.order.push((key, end));
            pending.extend_from_slice(run.children.slots());
        }
    }

    pub(super) fn ordered(&self) -> impl Iterator<Item = &Run> {
        self.order.iter().map(|(key, _)| &self.runs[*key])
    }

    pub(super) fn visible_len(&self) -> usize {
        self.order.last().map_or(0, |(_, end)| *end)
    }

    pub(super) fn visible_at(&self, offset: usize) -> Option<ElementId> {
        let i = self.order.partition_point(|(_, end)| *end <= offset);
        let (key, end) = *self.order.get(i)?;
        let run = &self.runs[key];
        Some(run.id_at(offset - (end - run.len)))
    }

    pub(super) fn visible_range_of(&self, id: ElementId) -> Option<std::ops::Range<usize>> {
        let key = self.containing(id)?;
        let run = &self.runs[key];
        let index = run.order_index;
        let start = index.checked_sub(1).map_or(0, |i| self.order[i].1);
        if self.order[index].1 == start {
            return Some(start..start);
        }
        let offset = start + (id.character - run.first.character) as usize;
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
                let run = &self.runs[key];
                let from = range.start.saturating_sub(start);
                let to = end.min(range.end) - start;
                ElementSpan::push(&mut spans, run.id_at(from), run.id_at(to - 1).character);
            }
            start = end;
        }
        Some(spans)
    }
}
