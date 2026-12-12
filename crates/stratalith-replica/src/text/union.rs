//! Runs of the union string, including hidden text. A run shares one insertion
//! and one set of deletion marks. Splitting preserves the implicit predecessor
//! links between consecutive scalars, including their concurrent sibling order.

use super::{ElementId, ElementSpan, OperationId, UndoneGroups, attach, deletion, element, reindex, run, tail, visible};
use std::collections::BTreeMap;

pub(super) use super::run::Run;

impl Run {
    pub(super) fn id_at(&self, offset: usize) -> ElementId {
        element::at(self.first, offset)
    }
}

#[derive(Default)]
pub(super) struct UnionString {
    runs: BTreeMap<ElementId, Run>,
    roots: Vec<ElementId>,
    // Document order and cumulative visible scalar offsets, including tombstones.
    order: Vec<(ElementId, usize)>,
}

fn predecessor(runs: &BTreeMap<ElementId, Run>, id: ElementId) -> Option<(ElementId, usize)> {
    let (&key, run) = runs.range(..=id).next_back()?;
    Some((key, run.len))
}

impl UnionString {
    fn containing(&self, id: ElementId) -> Option<ElementId> {
        run::containing(predecessor(&self.runs, id), id)
    }

    pub(super) fn contains(&self, id: ElementId) -> bool {
        run::covers(&self.runs, id, predecessor)
    }

    pub(super) fn replace(
        &mut self,
        op: &super::TextOperation,
        after: Option<ElementId>,
        deletes: &[ElementSpan],
        text: &str,
        undone: &UndoneGroups<OperationId, (u64, OperationId)>,
    ) {
        if tail::try_append(&mut self.runs, &mut self.roots, &mut self.order, undone, op, after, deletes, text) {
            return;
        }
        self.insert(op.id, op.timestamp, after, text);
        for span in deletes {
            self.delete(op.id, span);
        }
        self.index(undone);
    }

    fn insert(&mut self, id: OperationId, timestamp: u64, after: Option<ElementId>, text: &str) {
        if text.is_empty() {
            return;
        }
        let entry = after.and_then(|anchor| predecessor(&self.runs, anchor));
        let first = ElementId {
            insertion: id,
            character: 0,
        };
        attach::insert(&mut self.runs, &mut self.roots, after, entry, first, timestamp, text);
    }

    fn delete(&mut self, operation: OperationId, span: &ElementSpan) {
        let last = deletion::isolate(&mut self.runs, span, predecessor);
        for (_, run) in self.runs.range_mut(span.first..=last) {
            deletion::mark(run, operation);
        }
    }

    pub(super) fn index(&mut self, undone: &UndoneGroups<OperationId, (u64, OperationId)>) {
        reindex::head(&self.runs, &self.roots, &mut self.order, undone);
    }

    pub(super) fn ordered(&self) -> impl ExactSizeIterator<Item = &Run> {
        self.order.iter().map(|(key, _)| &self.runs[key])
    }

    pub(super) fn head_text(&self) -> String {
        reindex::head_text(&self.runs, &self.order)
    }

    pub(super) fn visible_len(&self) -> usize {
        visible::total(&self.order)
    }

    pub(super) fn visible_at(&self, offset: usize) -> Option<ElementId> {
        visible::visible_at(&self.order, offset)
    }

    pub(super) fn head_replace(&self, range: std::ops::Range<usize>, text: String) -> Option<super::TextEdit> {
        visible::head_replace(&self.order, range, text)
    }

    pub(super) fn visible_range_of(&self, id: ElementId) -> Option<std::ops::Range<usize>> {
        let key = self.containing(id)?;
        Some(visible::range_of(&self.order, key, id))
    }

    pub(super) fn head_spans(&self, range: std::ops::Range<usize>) -> Option<Vec<ElementSpan>> {
        visible::head_spans(&self.order, range)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::BTreeSet;

    #[test]
    fn reindex_keeps_visible_children_under_overlapping_deletions() {
        let op = |sequence| OperationId { writer: [1; 16], sequence, operation: 0 };
        let id = |sequence, character| ElementId { insertion: op(sequence), character };
        let [a, parent, z] = [0, 1, 2].map(|i| id(1, i));
        let [sprout, b] = [0, 1].map(|i| id(2, i));
        let mut union = UnionString::default();
        let mut undone = UndoneGroups::default();
        union.insert(op(1), 1, None, "a文z");
        union.insert(op(2), 2, Some(parent), "🌱b");
        union.index(&undone);
        union.delete(op(3), &ElementSpan { first: a, last: 1 });
        union.delete(op(4), &ElementSpan { first: parent, last: 2 });

        let mut check = |undone: &_, [x, y, child, end]: [usize; 4], expected: &[ElementId]| {
            union.index(undone);
            assert_eq!(union.order, [(a, x), (parent, y), (sprout, child), (z, end)]);
            assert_eq!(union.visible_len(), expected.len());
            for (i, &scalar) in expected.iter().enumerate() {
                assert_eq!(union.visible_at(i), Some(scalar));
            }
            assert_eq!(union.visible_at(expected.len()), None);
            let mut start = 0;
            for scalar in [a, parent, sprout, b, z] {
                let end = start + usize::from(expected.contains(&scalar));
                assert_eq!(union.visible_range_of(scalar), Some(start..end));
                start = end;
            }
            assert_eq!(union.visible_range_of(id(1, 3)), None);
            assert_eq!(union.visible_range_of(id(99, 0)), None);
        };
        check(&undone, [0, 0, 2, 2], &[sprout, b]);
        for (time, target, undo, ends, visible) in [
            (5, 3, true, [1, 1, 3, 3], &[a, sprout, b][..]),
            (6, 4, true, [1, 2, 4, 5], &[a, parent, sprout, b, z]),
            (7, 3, false, [0, 0, 2, 3], &[sprout, b, z]),
            (8, 2, true, [0, 0, 0, 1], &[z]),
            (9, 4, false, [0, 0, 0, 0], &[]),
            (10, 2, false, [0, 0, 2, 2], &[sprout, b]),
        ] {
            undone.set_undone(op(target), (time, op(time)), undo).unwrap();
            check(&undone, ends, visible);
        }
    }

    #[test]
    fn root_and_interior_insertions_keep_every_run_reachable_once() {
        let op = |writer| OperationId { writer: [writer; 16], sequence: 1, operation: 0 };
        let id = |writer, character| ElementId { insertion: op(writer), character };
        let long = "文🌱".repeat(1025);
        let mut union = UnionString::default();
        for (writer, after, text) in [
            (1, None, "abcd"),
            (2, Some(id(1, 3)), "xy"),
            (3, Some(id(2, 0)), "z"),
            (4, None, long.as_str()),
            (5, Some(id(1, 1)), long.as_str()),
            (6, Some(id(5, 1500)), "q"),
        ] {
            union.insert(op(writer), 7, after, text);
            let siblings = match after {
                Some(anchor) => &union.runs[&union.containing(anchor).unwrap()].children,
                None => &union.roots,
            };
            assert!(siblings.contains(&id(writer, 0)));
            let mut unseen: BTreeSet<_> = union.runs.keys().copied().collect();
            let mut pending = union.roots.clone();
            while let Some(key) = pending.pop() {
                assert!(unseen.remove(&key), "duplicate or missing run {key:?}");
                pending.extend(&union.runs[&key].children);
            }
            assert!(unseen.is_empty(), "unreachable runs {unseen:?}");
        }
    }

    #[test]
    fn split_after_keeps_visible_and_deleted_anchors_at_run_ends() {
        let insertion = OperationId { writer: [1; 16], sequence: 1, operation: 0 };
        let id = |character| ElementId { insertion, character };
        let other = OperationId { writer: [2; 16], ..insertion };
        let mut union = UnionString::default();
        union.insert(insertion, 1, None, &"🌱".repeat(1027));
        union.delete(other, &ElementSpan { first: id(1024), last: 1026 });

        for (anchor, first) in [(1023, 0), (1022, 0), (1024, 1024), (1026, 1025)] {
            assert_eq!(union.containing(id(anchor)), Some(id(first)));
            deletion::split_after(&mut union.runs, id(anchor), predecessor);
            assert_eq!(union.containing(id(anchor)), Some(id(first)));
            let run = &union.runs[&id(first)];
            assert_eq!(run.id_at(run.len - 1), id(anchor));
            assert_eq!(run.deletions.contains(&other), anchor >= 1024);
            if anchor < 1026 {
                assert_eq!(union.containing(id(anchor + 1)), Some(id(anchor + 1)));
            }
        }
        for missing in [id(1027), ElementId { insertion: other, character: 1026 }] {
            assert_eq!(union.containing(missing), None);
            deletion::split_after(&mut union.runs, missing, predecessor);
            assert_eq!(union.containing(missing), None);
        }
    }

    #[test]
    fn sibling_order_survives_all_deliveries_around_a_split_continuation() {
        let op = |writer, sequence, operation| {
            let mut bytes = [0; 16];
            bytes[15] = writer;
            OperationId { writer: bytes, sequence, operation }
        };
        let seed = op(1, 1, 0);
        let newer = op(0, 1, 0);
        let other_writer = op(2, 1, 0);
        let high_sequence = op(1, 3, 2);
        let low_sequence = op(1, 2, 2);
        let low_operation = op(1, 4, 1);
        let id = |insertion, character| ElementId { insertion, character };
        let expected = [
            id(seed, 0), id(newer, 0), id(other_writer, 0), id(seed, 1),
            id(high_sequence, 0), id(low_sequence, 0), id(low_operation, 0),
        ];
        let edits = [
            (newer, 8, "N"),
            (other_writer, 7, "W"),
            (high_sequence, 7, "H"),
            (low_sequence, 7, "L"),
            (low_operation, 7, "O"),
        ];
        let permutations = (1..=edits.len()).product::<usize>();
        for mut permutation in 0..permutations {
            let mut delivery = edits;
            for i in 1..delivery.len() {
                delivery.swap(i, permutation % (i + 1));
                permutation /= i + 1;
            }
            let mut union = UnionString::default();
            union.insert(seed, 7, None, "a🌱");
            for (insertion, timestamp, text) in delivery {
                union.insert(insertion, timestamp, Some(id(seed, 0)), text);
            }
            union.index(&UndoneGroups::default());
            assert_eq!(union.ordered().map(|r| r.text.as_str()).collect::<String>(), "aNW🌱HLO");
            assert_eq!(union.visible_len(), expected.len());
            for (offset, scalar) in expected.into_iter().enumerate() {
                assert_eq!(union.visible_at(offset), Some(scalar), "delivery {delivery:?}");
            }
        }
    }

    #[test]
    fn head_insert_requires_a_visible_tree_tail_for_incremental_indexing() {
        let op = |sequence| OperationId { writer: [1; 16], sequence, operation: 0 };
        let mut union = UnionString::default();
        let mut undone = UndoneGroups::default();
        let check = |u: &UnionString, expect_tail: bool| {
            let tail = u.order.last().map(|(key, _)| (u.runs[key].first, u.runs[key].len));
            for start in 0..=u.visible_len() {
                for end in start..=u.visible_len() {
                    let Some(crate::text::TextEdit::Replace { insert_after, deletes, .. }) =
                        u.head_replace(start..end, "x".into()) else { panic!() };
                    assert_eq!(element::extends_tail(tail, insert_after, &deletes),
                        expect_tail && start == u.visible_len());
                }
            }
        };
        check(&union, true);
        union.insert(op(1), 1, None, "a文");
        union.insert(op(2), 2, Some(ElementId { insertion: op(1), character: 1 }), "🌱");
        union.index(&undone);
        check(&union, true);
        for sequence in [2, 1] {
            undone.set_undone(op(sequence), (3, op(3)), true).unwrap();
            union.index(&undone);
            check(&union, false);
        }
    }

    #[test]
    fn inserted_chunks_link_exactly_at_scalar_boundaries() {
        let insertion = OperationId { writer: [3; 16], sequence: 1, operation: 0 };
        let id = |n: usize| ElementId { insertion, character: n as u32 };
        for len in [0, 1, 1023, 1024, 1025, 2048, 2049] {
            let text: String = "🌱a文".chars().cycle().take(len).collect();
            let mut union = UnionString::default();
            union.insert(insertion, 1, None, &text);
            union.index(&UndoneGroups::default());
            assert_eq!(union.runs.len(), len.div_ceil(1024));
            assert_eq!(union.visible_len(), len);
            assert_eq!(union.ordered().map(|r| r.text.as_str()).collect::<String>(), text);
            for (i, run) in union.ordered().enumerate() {
                let start = i * 1024;
                assert_eq!(run.first, id(start));
                assert_eq!(run.len, (len - start).min(1024));
                assert_eq!(run.text.chars().count(), run.len);
                let next = start + run.len;
                assert_eq!(run.children, if next < len { vec![id(next)] } else { vec![] });
            }
        }
    }

    #[test]
    fn multi_chunk_insert_preserves_existing_siblings_and_marks() {
        let op = |sequence| OperationId { writer: [4; 16], sequence, operation: 0 };
        let id = |sequence, character| ElementId { insertion: op(sequence), character };
        let parent = id(1, 0);
        let mut union = UnionString::default();
        union.insert(op(1), 1, None, "a");
        for (n, body) in [(2, "r"), (3, "xx"), (5, "zz"), (6, "L")] {
            union.insert(op(n), n, Some(parent), body);
        }
        union.delete(op(7), &ElementSpan { first: id(3, 0), last: 1 });
        let mut undone = UndoneGroups::default();
        undone.set_undone(op(5), (8, op(8)), true).unwrap();
        union.index(&undone);
        let siblings = |u: &UnionString| {
            u.runs.iter().filter(|(key, _)| **key != parent && key.insertion != op(9))
                .map(|(&key, run)| (key, run.first, run.text.clone(), run.len, run.timestamp,
                    run.deletions.clone(), run.children.clone()))
                .collect::<Vec<_>>()
        };
        let before = siblings(&union);
        let text = "文🌱".repeat(1025);
        union.insert(op(9), 4, Some(parent), &text);
        assert_eq!(union.runs[&parent].children, [2, 3, 9, 5, 6].map(|n| id(n, 0)));
        for (first, len) in [(0, 1024), (1024, 1024), (2048, 2)] {
            let run = &union.runs[&id(9, first)];
            assert_eq!((run.timestamp, run.len), (4, len));
            assert!(run.deletions.is_empty());
        }
        let mut expected = vec![parent, id(6, 0)];
        expected.extend((0..2050).map(|i| id(9, i)));
        expected.push(id(2, 0));
        for split in [false, true] {
            if split {
                let entry = predecessor(&union.runs, id(9, 1537));
                crate::text::cut::split_at(&mut union.runs, id(9, 1537), entry);
            }
            union.index(&undone);
            assert_eq!(siblings(&union), before);
            assert_eq!(union.visible_len(), expected.len());
            for (offset, &scalar) in expected.iter().enumerate() {
                assert_eq!(union.visible_at(offset), Some(scalar));
            }
        }
    }

    #[test]
    fn tail_text_matches_rebuild_at_unicode_chunk_boundaries() {
        use crate::text::{TextEdit, TextOperation};

        let mut union = UnionString::default();
        let mut undone = UndoneGroups::default();
        let mut expected = String::new();
        let mut after = None;
        let mut sequence = 0;
        for len in [0, 1, 1023, 1024, 1025, 2048, 2049] {
            for hidden in [true, false] {
                sequence += 1;
                let id = OperationId { writer: [1; 16], sequence, operation: 0 };
                let update = OperationId { writer: [2; 16], ..id };
                undone.set_undone(id, (sequence + 1, update), hidden).unwrap();
                let pattern = if hidden { "隠🌙" } else { "文🌱a" };
                let text: String = pattern.chars().cycle().take(len).collect();
                let edit = TextEdit::Replace { insert_after: after, deletes: vec![], text: text.clone() };
                let op = TextOperation { id, timestamp: sequence, edit };
                union.replace(&op, after, &[], &text, &undone);
                if !hidden {
                    expected.push_str(&text);
                }
                if len > 0 {
                    after = Some(ElementId { insertion: id, character: (len - 1) as u32 });
                }
                let incremental = union.order.clone();
                assert_eq!(union.head_text(), expected);
                union.index(&undone);
                assert_eq!(union.order, incremental);
                assert_eq!(union.head_text(), expected);
            }
        }
    }

    #[test]
    fn tail_updates_match_reindexing_across_hidden_chunks() {
        use crate::text::{TextEdit, TextOperation};
        let mut union = UnionString::default();
        let mut undone = UndoneGroups::default();
        let mut after = None;
        let mut expected = Vec::new();
        for sequence in 1..=3 {
            let id = OperationId { writer: [7; 16], sequence, operation: 0 };
            let text = "文🌱a".repeat(700);
            let op = TextOperation {
                id,
                timestamp: sequence,
                edit: TextEdit::Replace { insert_after: after, deletes: vec![], text: text.clone() },
            };
            if sequence == 2 {
                undone.set_undone(id, (4, id), true).unwrap();
            } else {
                expected.extend((0..2100).map(|character| ElementId { insertion: id, character }));
            }
            union.replace(&op, after, &[], &text, &undone);
            let incremental = union.order.clone();
            assert_eq!(union.visible_len(), expected.len());
            for (offset, &scalar) in expected.iter().enumerate() {
                assert_eq!(union.visible_at(offset), Some(scalar));
            }
            union.index(&undone);
            assert_eq!(incremental, union.order);
            after = Some(ElementId { insertion: id, character: 2099 });
        }
    }

    #[test]
    fn interior_split_preserves_siblings_and_visible_ids() {
        let op = |sequence| OperationId { writer: [1; 16], sequence, operation: 0 };
        let id = |character| ElementId { insertion: op(1), character };
        for hidden in [false, true] {
            let mut union = UnionString::default();
            union.insert(op(1), 1, None, "文a🌱");
            union.insert(op(2), 2, Some(id(2)), "x");
            union.insert(op(3), 3, Some(id(2)), "y");
            union.insert(op(4), 4, None, "z");
            if hidden {
                union.delete(op(5), &ElementSpan { first: id(0), last: 2 });
            }
            let undone = UndoneGroups::default();
            union.index(&undone);
            let children = union.runs[&id(0)].children.clone();
            assert_eq!(children.len(), 2);
            let ids = |u: &UnionString| {
                (0..u.visible_len()).map(|i| u.visible_at(i).unwrap()).collect::<Vec<_>>()
            };
            let before = ids(&union);
            let entry = predecessor(&union.runs, id(1));
            crate::text::cut::split_at(&mut union.runs, id(1), entry);
            union.index(&undone);
            assert_eq!(union.runs[&id(0)].children, vec![id(1)]);
            assert_eq!(union.runs[&id(1)].children, children);
            assert_eq!(ids(&union), before);
        }
    }

    #[test]
    fn insert_at_hidden_final_ids_keeps_the_anchor_and_its_descendants() {
        let op = |sequence| OperationId { writer: [2; 16], sequence, operation: 0 };
        let id = |sequence, character| ElementId { insertion: op(sequence), character };
        // Exercise the final two scalar IDs without allocating the preceding text.
        let left = id(1, u32::MAX - 1);
        let right = id(1, u32::MAX);
        let mut union = UnionString::default();
        union.roots.push(left);
        union.runs.insert(left, Run {
            first: left,
            text: "文🌱".into(),
            len: 2,
            timestamp: 1,
            children: Vec::new(),
            deletions: BTreeSet::from([op(2)]),
        });
        union.insert(op(3), 3, Some(right), "x");
        assert_eq!(union.runs[&left].children, [id(3, 0)]);
        union.insert(op(4), 4, Some(left), "y");
        assert_eq!(union.runs[&left].children, [right, id(4, 0)]);
        assert_eq!(union.runs[&right].children, [id(3, 0)]);
        let mut undone = UndoneGroups::default();
        union.index(&undone);
        assert_eq!(union.visible_len(), 2);
        assert_eq!(union.visible_at(0), Some(id(4, 0)));
        assert_eq!(union.visible_at(1), Some(id(3, 0)));
        undone.set_undone(op(2), (5, op(5)), true).unwrap();
        union.index(&undone);
        assert_eq!(union.visible_len(), 4);
        for (i, key) in [left, id(4, 0), right, id(3, 0)].into_iter().enumerate() {
            assert_eq!(union.visible_at(i), Some(key));
        }
    }

    #[test]
    fn deleting_across_chunks_preserves_hidden_siblings_and_scalar_order() {
        use crate::text::{TextEdit, TextOperation, TextRevision, TextState};

        let op = |writer| OperationId { writer: [writer; 16], sequence: 1, operation: 0 };
        let id = |writer, character| ElementId { insertion: op(writer), character };
        let prefix = "文".repeat(1022);
        let mut state = TextState::default();
        state.union.insert(op(1), 1, None, &format!("{prefix}甲乙丙丁"));
        state.union.insert(op(2), 2, Some(id(1, 1022)), "🌱水");
        state.union.insert(op(3), 2, Some(id(1, 1022)), "隠");
        state.undone_groups.set_undone(op(3), (3, op(4)), true).unwrap();
        state.union.index(&state.undone_groups);

        let check = |s: &TextState, deleted: bool| {
            let mut expected: Vec<_> = (0..1022).map(|i| id(1, i)).collect();
            if !deleted {
                expected.extend([id(1, 1022), id(2, 0), id(2, 1), id(1, 1023), id(1, 1024)]);
            }
            expected.push(id(1, 1025));
            let actual: Vec<_> = (0..s.union.visible_len()).map(|i| s.union.visible_at(i).unwrap()).collect();
            assert_eq!(actual, expected);
            let tail = if deleted { "丁" } else { "甲🌱水乙丙丁" };
            let actual = TextRevision::head(s).text();
            let from_marks: String = s.union.ordered()
                .filter(|run| run.visible(|op| !s.undone_groups.is_undone(op)))
                .map(|run| run.text.as_str())
                .collect();
            assert_eq!(actual, format!("{prefix}{tail}"));
            assert_eq!(actual, from_marks);
            assert!(s.union.runs[&id(3, 0)].deletions.is_empty());
        };
        check(&state, false);
        let edit = state.union.head_replace(1022..1027, String::new()).unwrap();
        let deletion = TextOperation { id: op(5), timestamp: 4, edit };
        let TextEdit::Replace { insert_after, deletes, text } = &deletion.edit else { panic!() };
        state.union.replace(&deletion, *insert_after, deletes, text, &state.undone_groups);
        check(&state, true);
        for (time, undo) in [(5, true), (6, false)] {
            state.undone_groups.set_undone(deletion.id, (time, op(time as u8 + 1)), undo).unwrap();
            state.union.index(&state.undone_groups);
            check(&state, !undo);
        }
    }

    #[test]
    fn all_deletion_pairs_keep_exact_marks_and_skip_concurrent_children() {
        let op = |writer| OperationId { writer: [writer; 16], sequence: 1, operation: 0 };
        let id = |character| ElementId { insertion: op(1), character };
        let child = ElementId { insertion: op(2), character: 0 };
        let ranges = || (0..4).flat_map(|a| (a..4).map(move |b| (a, b)));
        for first in ranges() {
            for second in ranges() {
                let mut union = UnionString::default();
                union.insert(op(1), 1, None, "a文🌱z");
                union.insert(op(2), 2, Some(id(1)), "猫");
                let mut marks = [id(0), id(1), child, id(2), id(3)].map(|k| (k, BTreeSet::new()));
                for (mark, (lo, hi)) in [(op(3), first), (op(4), second), (op(3), first)] {
                    union.delete(mark, &ElementSpan { first: id(lo), last: hi });
                    union.index(&UndoneGroups::default());
                    let mut offset = 0;
                    for (key, expected) in &mut marks {
                        if key.insertion == op(1) && (lo..=hi).contains(&key.character) {
                            expected.insert(mark);
                        }
                        let run = &union.runs[&union.containing(*key).unwrap()];
                        assert_eq!(run.deletions, *expected, "{first:?} {second:?} {key:?}");
                        if expected.is_empty() {
                            assert_eq!(union.visible_at(offset), Some(*key));
                            offset += 1;
                        }
                    }
                    assert_eq!(union.visible_len(), offset);
                }
            }
        }
    }

    #[test]
    fn delete_marks_only_the_inclusive_span_at_the_id_limit() {
        let operation = |sequence| OperationId { writer: [0; 16], sequence, operation: 0 };
        let id = |sequence, character| ElementId { insertion: operation(sequence), character };
        for end in [u32::MAX - 1, u32::MAX] {
            let mut union = UnionString::default();
            for sequence in 0..3 {
                let first = id(sequence, u32::MAX - 3);
                union.runs.insert(first, Run {
                    first,
                    text: "a文🌱z".into(),
                    len: 4,
                    deletions: BTreeSet::new(),
                    timestamp: 0,
                    children: Vec::new(),
                });
            }
            let first = id(1, u32::MAX - 2);
            union.delete(operation(3), &ElementSpan { first, last: end });
            let mut marked = String::new();
            for run in union.runs.values() {
                assert_eq!(run.len, run.text.chars().count());
                let deleted = run.deletions.contains(&operation(3));
                for i in 0..run.len {
                    let scalar = run.id_at(i);
                    assert_eq!(deleted, scalar.insertion == first.insertion
                        && (first.character..=end).contains(&scalar.character));
                }
                if deleted {
                    marked.push_str(&run.text);
                }
            }
            assert_eq!(marked, if end == u32::MAX { "文🌱z" } else { "文🌱" });
        }
    }
}
