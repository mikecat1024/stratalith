use super::{STATE, browser_boundary, convert, relay, with_editor};
use std::cell::RefCell;
use stratalith_core::{CheckpointReader, EditorEngine};

thread_local! {
    static OPENING: RefCell<Option<CheckpointReader>> = const { RefCell::new(None) };
}

#[unsafe(no_mangle)]
extern "C" fn rich_text_draft(first: usize) -> bool {
    convert(|_| {
        with_editor(|editor| editor.snapshot_since(first))
            .ok_or_else(|| "Invalid draft operation index".into())
    })
}

#[unsafe(no_mangle)]
extern "C" fn rich_text_count() -> usize {
    with_editor(|editor| editor.operation_count())
}

/// Return just the visible tree at this point in the local operation log.
#[unsafe(no_mangle)]
extern "C" fn rich_text_version(count: usize) -> bool {
    use stratalith_document::binary;
    convert(|_| {
        with_editor(|editor| {
            if count == editor.operation_count() {
                return Ok(binary::encode(editor.document()));
            }
            Ok(binary::encode(&editor.document_at(count)?))
        })
    })
}

#[unsafe(no_mangle)]
extern "C" fn rich_text_checkpoint(previous: usize) -> bool {
    convert(|_| {
        with_editor(|editor| editor.checkpoint_update(previous))
            .ok_or_else(|| "Invalid checkpoint prefix".into())
    })
}

#[unsafe(no_mangle)]
extern "C" fn rich_text_saved(count: usize) {
    with_editor(|editor| editor.checkpoint_saved(count));
}

#[unsafe(no_mangle)]
extern "C" fn merge_rich_text_draft() -> bool {
    convert(|bytes| with_editor(|editor| editor.merge_local_snapshot(bytes)))
}

#[unsafe(no_mangle)]
extern "C" fn restore_rich_text() -> bool {
    convert(|bytes| install(EditorEngine::from_snapshot(bytes)?))
}

fn install(mut editor: EditorEngine) -> Result<Vec<u8>, String> {
    STATE.with_borrow_mut(|peer| {
        if peer.connected {
            return Err("Cannot restore a draft during a relay session".into());
        }
        editor.set_text_boundary(browser_boundary);
        *peer = relay::Peer::new(editor);
        Ok(Vec::new())
    })
}

#[unsafe(no_mangle)]
extern "C" fn begin_draft() -> bool {
    convert(|input| {
        let reader = CheckpointReader::new(input)?;
        OPENING.set(Some(reader));
        Ok(Vec::new())
    })
}

#[unsafe(no_mangle)]
extern "C" fn read_draft_pages() -> bool {
    convert(|input| {
        OPENING.with_borrow_mut(|opening| {
            opening
                .as_mut()
                .ok_or("Missing draft reader")?
                .push(input)?;
            Ok(Vec::new())
        })
    })
}

#[unsafe(no_mangle)]
extern "C" fn finish_draft(first: usize, undo_size: usize) -> bool {
    convert(|input| {
        let (undo, suffix) = input
            .split_at_checked(undo_size)
            .ok_or("Incomplete undo window")?;
        let reader = OPENING.take().ok_or("Missing draft reader")?;
        install(reader.finish(first, undo, suffix)?)
    })
}

#[unsafe(no_mangle)]
extern "C" fn cancel_draft() {
    OPENING.set(None);
}

#[unsafe(no_mangle)]
extern "C" fn required_undo_page(redo: bool) -> usize {
    with_editor(|editor| editor.required_undo_page(redo).map_or(0, |n| n + 1))
}

#[unsafe(no_mangle)]
extern "C" fn load_undo_page(index: usize) -> bool {
    convert(|bytes| {
        with_editor(|editor| editor.load_undo_page(index, bytes))?;
        Ok(Vec::new())
    })
}
