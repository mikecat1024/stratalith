mod command;
#[cfg(feature = "sync")]
mod relay;
mod selection;
use crate::markdown::{convert, with_markdown};
use selection::{selection, tracked};
use std::cell::RefCell;
use stratalith_core::{Affinity, BlockSpan, EditorEngine, TextBlockPosition, TextMotion, builder};

#[link(wasm_import_module = "host")]
unsafe extern "C" {
    fn text_boundary(utf8: *const u8, len: usize, offset: usize, left: bool, word: bool) -> usize;
}

fn browser_boundary(text: &str, offset: usize, motion: TextMotion) -> Option<usize> {
    let left = matches!(motion, TextMotion::Left | TextMotion::WordLeft);
    let word = matches!(motion, TextMotion::WordLeft | TextMotion::WordRight);
    // SAFETY: The host reads the UTF-8 slice synchronously. Both offsets count scalars.
    let next = unsafe { text_boundary(text.as_ptr(), text.len(), offset, left, word) };
    (next != offset).then_some(next)
}

enum State {
    Standalone(Box<EditorEngine>),
    #[cfg(feature = "sync")]
    Relay(Box<relay::Peer>),
}

thread_local! { static STATE: RefCell<State> = RefCell::new(State::Standalone(Box::new(empty_editor()))); }

fn with_editor<T>(f: impl FnOnce(&mut EditorEngine) -> T) -> T {
    STATE.with_borrow_mut(|state| match state {
        State::Standalone(editor) => f(editor),
        #[cfg(feature = "sync")]
        State::Relay(peer) => f(peer.editor()),
    })
}

fn empty_editor() -> EditorEngine {
    let document = builder::document([builder::paragraph([])]).unwrap();
    let selection = BlockSpan::caret(TextBlockPosition {
        block: document.blocks()[0],
        offset: 0,
        affinity: Affinity::Downstream,
    });
    let mut editor = EditorEngine::new(document, selection).unwrap();
    editor.set_text_boundary(browser_boundary);
    editor
}

#[unsafe(no_mangle)]
extern "C" fn rich_text_state() -> bool {
    convert(|_| Ok(with_editor(|editor| editor.snapshot())))
}

#[unsafe(no_mangle)]
extern "C" fn restore_rich_text() -> bool {
    convert(|bytes| {
        STATE.with_borrow_mut(|state| match state {
            State::Standalone(current) => {
                let mut editor = EditorEngine::from_snapshot(bytes)?;
                editor.set_text_boundary(browser_boundary);
                **current = editor;
                Ok(Vec::new())
            }
            #[cfg(feature = "sync")]
            State::Relay(_) => Err("Cannot restore a draft during a relay session".into()),
        })
    })
}

#[unsafe(no_mangle)]
extern "C" fn document_markdown() -> bool {
    convert(|_| {
        with_editor(|editor| {
            with_markdown(|markdown| markdown.serialize(editor.document()))
                .map(String::into_bytes)
                .map_err(|error| error.to_string())
        })
    })
}

/// Serializes a range of the current editor document. Coordinates use block preorder.
#[unsafe(no_mangle)]
extern "C" fn selected_markdown(
    anchor: usize,
    start: usize,
    focus: usize,
    end: usize,
    affinity: usize,
    clipboard: bool,
) -> bool {
    convert(|_| {
        with_editor(|editor| {
            let doc = editor.document();
            let coords = [anchor, start, focus, end, affinity];
            let selected = if affinity == 4 {
                let range = tracked(editor, coords)?;
                with_markdown(|md| md.copy_selection(editor, range))
            } else if clipboard {
                // Copy ranges can include a synthetic unit for an empty heading
                // or a structural block. These are not editable caret positions.
                let range = selection(doc, coords)?;
                with_markdown(|md| md.serialize_selection(doc, range))
            } else {
                let range = selection(doc, coords)?;
                let fragment = doc.extract(range).map_err(|error| error.to_string())?;
                with_markdown(|markdown| markdown.serialize_fragment(&fragment))
            };
            selected
                .map(String::into_bytes)
                .map_err(|error| error.to_string())
        })
    })
}

#[cfg(feature = "sync")]
#[unsafe(no_mangle)]
extern "C" fn start_sharing() -> bool {
    convert(|input| {
        with_editor(|editor| {
            let writer = input
                .try_into()
                .map_err(|_| "Expected a 16-byte writer ID")?;
            editor.start_sharing(writer).map_err(|e| e.to_string())?;
            Ok(Vec::new())
        })
    })
}

/// An empty buffer marks the current end of the operation log.
#[cfg(feature = "sync")]
#[unsafe(no_mangle)]
extern "C" fn document_operation(index: usize) -> bool {
    convert(|_| {
        Ok(with_editor(|editor| {
            editor
                .operations()
                .get(index)
                .map_or_else(Vec::new, |op| op.to_bytes())
        }))
    })
}

#[cfg(feature = "sync")]
#[unsafe(no_mangle)]
extern "C" fn apply_document_operation(
    anchor: usize,
    start: usize,
    focus: usize,
    end: usize,
    affinity: usize,
) -> bool {
    convert(|input| {
        with_editor(|editor| {
            let cursor = tracked(editor, [anchor, start, focus, end, affinity])?;
            let op = stratalith_core::collaboration::DocumentOperation::from_bytes(input)?;
            let result = editor
                .apply_remote_checked(&op, cursor, |before, after| {
                    with_markdown(|md| md.accepts_structure(before, after))
                })
                .map_err(|e| e.to_string())?;
            Ok(match result {
                stratalith_core::collaboration::ApplyOutcome::Applied => editor.snapshot(),
                stratalith_core::collaboration::ApplyOutcome::Duplicate => Vec::new(),
            })
        })
    })
}
