//! WebAssembly entry points for plain-text editing, rich-text editing and Markdown conversion.
//! Plain-text host positions and patch ranges are UTF-16 offsets.

#![cfg(target_arch = "wasm32")]

mod input;
mod markdown;
mod patch;
mod rich_text;
mod utf16;

use input::Input;
use std::{cell::RefCell, time::Duration};
use stratalith_core::{
    Affinity, BlockSpan, Command, Document, EditorEngine, NodeId, NodeKind, TextBlockPosition,
    builder,
};
use stratalith_document::kind;

struct View {
    text: String,
    // UTF-8 start of each paragraph in the joined text.
    blocks: Vec<(NodeId, usize)>,
}

impl View {
    fn render(document: &Document) -> Self {
        let mut text = String::new();
        let mut blocks = Vec::new();
        for &id in document.blocks() {
            if !blocks.is_empty() {
                text.push('\n');
            }
            blocks.push((id, text.len()));
            for &child in document.node(id).unwrap().children() {
                match document.node(child).unwrap().kind() {
                    NodeKind::Text(kind::Text(value)) => text.push_str(value),
                    NodeKind::HardBreak(_) => text.push('\n'),
                    _ => unreachable!("unexpected inline in plain-text editor"),
                }
            }
        }
        Self { text, blocks }
    }

    fn position(&self, offset: usize) -> Option<TextBlockPosition> {
        let byte = utf16::byte_offset(self.text.as_bytes(), offset)?;
        let index = self.blocks.partition_point(|&(_, start)| start <= byte) - 1;
        let (block, start) = self.blocks[index];
        Some(TextBlockPosition {
            block,
            offset: self.text[start..byte].chars().count(),
            affinity: Affinity::Downstream,
        })
    }

    fn offset(&self, position: TextBlockPosition) -> usize {
        let &(_, start) = self
            .blocks
            .iter()
            .find(|&&(id, _)| id == position.block)
            .unwrap();
        utf16::offset(self.text.as_bytes(), start)
            + self.text[start..]
                .chars()
                .take(position.offset)
                .map(char::len_utf16)
                .sum::<usize>()
    }
}

// Trim equal scalar values so a replacement never splits a surrogate pair.
fn patch<'a>(before: &str, after: &'a str) -> (usize, usize, &'a str) {
    let (prefix, old_end, new_end) = patch::bounds(before.as_bytes(), after.as_bytes());
    let start = utf16::offset(before.as_bytes(), prefix);
    let removed = &before.as_bytes()[prefix..old_end];
    (
        start,
        start + utf16::offset(removed, removed.len()),
        &after[prefix..new_end],
    )
}

struct Session {
    engine: EditorEngine,
    view: View,
}

impl Session {
    fn new() -> Option<Self> {
        let document = builder::document([builder::paragraph([])]).ok()?;
        let view = View::render(&document);
        let engine = EditorEngine::new(document, BlockSpan::caret(view.position(0)?)).ok()?;
        Some(Self { engine, view })
    }

    fn selection(&self, anchor: usize, focus: usize) -> Option<stratalith_core::Selection> {
        // Preserve the core's affinity when the browser echoes our selection.
        let current = self.engine.view().selection_positions();
        let endpoint = |offset, previous| {
            if self.view.offset(previous) == offset {
                Some(previous)
            } else {
                self.view.position(offset)
            }
        };
        self.engine
            .view()
            .track_selection(BlockSpan::new(
                endpoint(anchor, current.anchor())?,
                endpoint(focus, current.focus())?,
            ))
            .ok()
    }
}

thread_local! {
    static SESSION: RefCell<Option<Session>> = RefCell::new(Session::new());
    // The host writes its input before execute can report a session error.
    static INPUT: RefCell<Input> = const { RefCell::new(Input::new()) };
}

/// InsertText initially sees an empty input. On success write `len` UTF-8
/// bytes to the returned non-null pointer before executing InsertText.
/// The next `prepare_input` invalidates the pointer. Zero length succeeds
/// and permits no writes.
/// Lengths above `isize::MAX` and failed reservations return null. InsertText
/// then fails until a successful prepare. Other commands do not use this input.
#[unsafe(no_mangle)]
extern "C" fn prepare_input(len: usize) -> *mut u8 {
    INPUT.with_borrow_mut(|input| input.prepare(len))
}

#[unsafe(no_mangle)]
extern "C" fn select(anchor: usize, focus: usize) -> bool {
    SESSION.with_borrow_mut(|session| {
        let Some(s) = session else {
            return false;
        };
        s.selection(anchor, focus)
            .is_some_and(|selection| s.engine.set_selection(selection).is_ok())
    })
}

#[link(wasm_import_module = "host")]
unsafe extern "C" {
    fn update(start: usize, end: usize, utf8: *const u8, len: usize, anchor: usize, focus: usize);
}

/// Opcodes 0..5 are InsertText, Backspace, Delete, Enter, Undo, Redo.
/// Opcodes 6..8 are InsertHardBreak, IndentListItem, OutdentListItem.
/// A successful command (including a no-op) synchronously delivers one patch.
/// An unavailable session, invalid command, text or position returns false without invoking the host.
#[unsafe(no_mangle)]
extern "C" fn execute(op: u32, anchor: usize, focus: usize, millis: u32) -> bool {
    SESSION.with_borrow_mut(|session| {
        let Some(s) = session else {
            return false;
        };
        let Some(selection) = s.selection(anchor, focus) else {
            return false;
        };
        let command = match op {
            0 => {
                let Some(text) = INPUT.with_borrow(|input| {
                    std::str::from_utf8(input.get()?).ok().map(str::to_owned)
                }) else {
                    return false;
                };
                Command::InsertText(text)
            }
            1 => Command::Backspace,
            2 => Command::Delete,
            3 => Command::Enter,
            4 => Command::Undo,
            5 => Command::Redo,
            6 => Command::InsertHardBreak,
            7 => Command::IndentListItem,
            8 => Command::OutdentListItem,
            _ => return false,
        };
        let Ok(committed) = s.engine.execute(
            command,
            selection,
            Some(Duration::from_millis(millis.into())),
        ) else {
            return false;
        };
        if committed.is_empty() {
            // A no-op keeps the host selection, including a move since the last selection event.
            s.engine.set_selection(selection).unwrap();
        }
        let next = View::render(s.engine.document());
        let (start, end, insert) = patch(&s.view.text, &next.text);
        let selection = s.engine.view().selection_positions();
        // SAFETY: host reads these bytes synchronously, before next is moved or dropped.
        unsafe {
            update(
                start,
                end,
                insert.as_ptr(),
                insert.len(),
                next.offset(selection.anchor()),
                next.offset(selection.focus()),
            )
        };
        s.view = next;
        true
    })
}
