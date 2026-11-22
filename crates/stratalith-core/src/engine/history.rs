use crate::{Document, Selection};
use std::time::Duration;

pub enum HistoryCommand {
    Undo,
    Redo,
}

const TYPING_GROUP_DELAY: Duration = Duration::from_millis(500);

#[derive(Default)]
pub(super) struct History {
    undo: Vec<HistoryEntry>,
    redo: Vec<HistoryEntry>,
    last_typing_at: Option<Duration>,
}

// Only the inactive document is stored. Undo and redo exchange it with the live one.
struct HistoryEntry {
    document: Document,
    before: Selection,
    after: Selection,
}

impl History {
    pub(super) fn break_typing_group(&mut self) {
        self.last_typing_at = None;
    }

    pub(super) fn record(
        &mut self,
        before_document: Document,
        before: Selection,
        after: Selection,
        typing_at: Option<Duration>,
    ) {
        let continues_typing = typing_at
            .zip(self.last_typing_at)
            .and_then(|(now, last)| now.checked_sub(last))
            .is_some_and(|gap| gap <= TYPING_GROUP_DELAY);
        if let Some(previous) = self
            .undo
            .last_mut()
            .filter(|previous| continues_typing && previous.after == before)
        {
            previous.after = after;
        } else {
            self.undo.push(HistoryEntry {
                document: before_document,
                before,
                after,
            });
        }
        self.redo.clear();
        self.last_typing_at = typing_at;
    }

    pub(super) fn execute(
        &mut self,
        command: HistoryCommand,
        document: &mut Document,
        selection: &mut Selection,
    ) -> bool {
        match command {
            HistoryCommand::Undo => self.undo(document, selection),
            HistoryCommand::Redo => self.redo(document, selection),
        }
    }

    fn undo(&mut self, document: &mut Document, selection: &mut Selection) -> bool {
        let Some(mut entry) = self.undo.pop() else {
            return false;
        };
        entry.document = document.restore_snapshot_document(entry.document);
        *selection = entry.before;
        self.redo.push(entry);
        self.break_typing_group();
        true
    }

    fn redo(&mut self, document: &mut Document, selection: &mut Selection) -> bool {
        let Some(mut entry) = self.redo.pop() else {
            return false;
        };
        entry.document = document.restore_snapshot_document(entry.document);
        *selection = entry.after;
        self.undo.push(entry);
        self.break_typing_group();
        true
    }
}
