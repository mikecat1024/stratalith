//! A causal chain of individual scalar insertions has implicit predecessor
//! links. Keep only the start of each consecutive ID range. A branch, delete
//! or toggle converts that leaf to the general text CRDT with the original IDs.

use super::{ApplyError, ElementSpan, OperationId, TextEdit, TextOperation};
use deltalith_replica::text::{ElementId, TextLoader, TextProjection};
use std::ops::Range;

struct Segment {
    first: OperationId,
    offset: usize,
}

#[derive(Default)]
pub(super) struct Chain {
    text: String,
    len: usize,
    segments: Vec<Segment>,
}

impl Chain {
    fn element(&self, index: usize) -> Option<ElementId> {
        if index >= self.len {
            return None;
        }
        let segment = &self.segments[self.segments.partition_point(|s| s.offset <= index) - 1];
        Some(ElementId {
            insertion: OperationId {
                sequence: segment.first.sequence + (index - segment.offset) as u64,
                ..segment.first
            },
            character: 0,
        })
    }
    fn offset(&self, id: ElementId) -> Option<usize> {
        if id.character != 0 {
            return None;
        }
        self.segments.iter().rev().find_map(|s| {
            if s.first.writer != id.insertion.writer {
                return None;
            }
            let delta =
                usize::try_from(id.insertion.sequence.checked_sub(s.first.sequence)?).ok()?;
            let offset = s.offset.checked_add(delta)?;
            (self.element(offset) == Some(id)).then_some(offset)
        })
    }
    fn predecessor(&self, index: usize) -> Option<ElementId> {
        index.checked_sub(1).and_then(|i| self.element(i))
    }
    fn append(&mut self, op: &TextOperation) -> bool {
        let TextEdit::Replace {
            insert_after,
            deletes,
            text,
        } = &op.edit
        else {
            return false;
        };
        if !deletes.is_empty()
            || text.chars().count() != 1
            || *insert_after != self.predecessor(self.len)
        {
            return false;
        }
        if !insert_after.is_some_and(|prev| {
            prev.insertion.writer == op.id.writer
                && prev.insertion.sequence.checked_add(1) == Some(op.id.sequence)
        }) {
            self.segments.push(Segment {
                first: op.id,
                offset: self.len,
            });
        }
        self.text.push_str(text);
        self.len += 1;
        true
    }
    fn operations(&self) -> impl Iterator<Item = TextOperation> + '_ {
        self.text.chars().enumerate().map(|(index, ch)| {
            let id = self.element(index).unwrap().insertion;
            TextOperation {
                id,
                timestamp: id.sequence,
                edit: TextEdit::Replace {
                    insert_after: self.predecessor(index),
                    deletes: Vec::new(),
                    text: ch.to_string(),
                },
            }
        })
    }
    fn to_loader(&self) -> Result<TextLoader, ApplyError> {
        let mut loader = TextLoader::default();
        for operation in self.operations() {
            loader.push(&operation)?;
        }
        Ok(loader)
    }

    fn spans(&self, range: Range<usize>) -> Option<Vec<ElementSpan>> {
        if range.start > range.end || range.end > self.len {
            return None;
        }
        Some(
            range
                .map(|i| ElementSpan {
                    first: self.element(i).unwrap(),
                    last: 0,
                })
                .collect(),
        )
    }
}

#[derive(Default)]
pub(crate) struct Pending {
    chain: Chain,
    tree: Option<TextLoader>,
}
impl Pending {
    pub(super) fn extend_run(&mut self, previous: OperationId, text: &str) -> bool {
        if self.tree.is_some()
            || self.chain.predecessor(self.chain.len)
                != Some(ElementId {
                    insertion: previous,
                    character: 0,
                })
        {
            return false;
        }
        self.chain.text.push_str(text);
        self.chain.len += text.chars().count();
        true
    }

    pub(super) fn push(&mut self, op: TextOperation) -> Result<(), ApplyError> {
        if let Some(loader) = &mut self.tree {
            return loader.push(&op);
        }
        if !self.chain.append(&op) {
            let mut loader = self.chain.to_loader()?;
            loader.push(&op)?;
            self.chain = Chain::default();
            self.tree = Some(loader);
        }
        Ok(())
    }
    pub(super) fn finish(self) -> Leaf {
        match self.tree {
            None => Leaf::Chain(self.chain),
            Some(loader) => Leaf::Tree(Box::new(loader.finish())),
        }
    }
}

pub(super) enum Leaf {
    Chain(Chain),
    Tree(Box<TextProjection>),
}
impl Default for Leaf {
    fn default() -> Self {
        Self::Chain(Chain::default())
    }
}

impl Leaf {
    pub(super) fn apply(&mut self, op: &TextOperation) -> Result<(), ApplyError> {
        if let Self::Chain(chain) = self {
            if chain.append(op) {
                return Ok(());
            }
            let replica = chain.to_loader()?.finish();
            *self = Self::Tree(Box::new(replica));
        }
        let Self::Tree(tree) = self else {
            unreachable!()
        };
        tree.apply_entry(op)
    }
    pub(super) fn text(&self) -> String {
        match self {
            Self::Chain(c) => c.text.clone(),
            Self::Tree(t) => t.text(),
        }
    }
    pub(super) fn visible_len(&self) -> usize {
        match self {
            Self::Chain(c) => c.len,
            Self::Tree(t) => t.visible_len(),
        }
    }
    pub(super) fn element_at(&self, i: usize) -> Option<ElementId> {
        match self {
            Self::Chain(c) => c.element(i),
            Self::Tree(t) => t.element_at(i),
        }
    }
    pub(super) fn element_spans(&self, range: Range<usize>) -> Option<Vec<ElementSpan>> {
        match self {
            Self::Chain(c) => c.spans(range),
            Self::Tree(t) => t.element_spans(range),
        }
    }
    pub(super) fn visible_range_of(&self, id: ElementId) -> Option<Range<usize>> {
        match self {
            Self::Chain(c) => c.offset(id).map(|i| i..i + 1),
            Self::Tree(t) => t.visible_range_of(id),
        }
    }
    pub(super) fn prepare_replace(&self, range: Range<usize>, text: String) -> Option<TextEdit> {
        match self {
            Self::Tree(t) => t.prepare_replace(range, text),
            Self::Chain(c) => Some(TextEdit::Replace {
                insert_after: c.predecessor(range.start),
                deletes: c.spans(range)?,
                text,
            }),
        }
    }
    pub(super) fn validate_replace(
        &self,
        id: OperationId,
        edit: &TextEdit,
    ) -> Result<(), ApplyError> {
        let chain = match self {
            Self::Tree(tree) => return tree.validate_insertion(id, edit),
            Self::Chain(chain) => chain,
        };
        let TextEdit::Replace {
            insert_after,
            deletes,
            text,
        } = edit
        else {
            return Err(ApplyError::ConflictingOperation(id));
        };
        let validate = |element: ElementId| {
            if chain.offset(element).is_some() {
                return Ok(());
            }
            if element.insertion == id
                || chain
                    .offset(ElementId {
                        character: 0,
                        ..element
                    })
                    .is_some()
            {
                return Err(ApplyError::InvalidElement(element));
            }
            Err(ApplyError::MissingDependency(element.insertion))
        };
        if let Some(anchor) = insert_after
            && !text.is_empty()
        {
            validate(*anchor)?;
        }
        for span in deletes {
            validate(span.first)?;
            if span.last != 0 {
                return Err(ApplyError::InvalidElement(ElementId {
                    character: span.last,
                    ..span.first
                }));
            }
        }
        Ok(())
    }
}
