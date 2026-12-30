# Stratalith editor

Start with [stratalith-core](src/lib.rs) to embed the editor in Rust.
It applies editing commands to the [document](../stratalith-document) model
and uses [replica](../deltalith-replica) for text edits and undo.
The default cursor moves by Unicode scalar and separates words at whitespace.
Use `EditorEngine::set_text_boundary` for platform-specific grapheme and word navigation.
Use `collaboration::open_session` with an editor and target, even before
connecting a transport. Dispatch through `collaboration::execute` and persist
`session.replica.snapshot()`. On restart, pass the result of
`EditorEngine::from_snapshot` to `open_session` with the same target. Keep
the session alive across disconnects and subscribe again when reconnecting.

## Save and reopen a document

Version 5 checkpoints store the operations that define the document, the
current selection and local undo groups with their selection anchors.
The archive retains every operation for offline sync. Its size still grows
with editing history.

Each complete page holds 256 operations. Consecutive single-character
appends can be indexed directly from a range of IDs and a UTF-8 string.
Reopening scans all operation pages to rebuild the document and its indexes.
Older pages stay compressed after indexing. Use `operation_count()` for the
length and `operation_at(index)` for an individual record. The latter caches
the decoded page. Calling `operations()` materializes the full archive.

Use `snapshot()` for a standalone checkpoint. For incremental saves, pass
the saved operation count to `snapshot_since`. Replace the 28-byte header
and append the remaining bytes. If the count is zero, replace the entire
snapshot.

For a store with separate pages, use `checkpoint_update` with the operation
count of the last durable checkpoint. The first two little-endian u32 values
tell you how many operation pages and undo pages to keep. Replace the metadata
and remaining pages in one transaction, then call `checkpoint_saved` with the
count you actually wrote. See the [IndexedDB adapter](../../examples/web/draft.ts).

Use `CheckpointReader` to stream operation pages and load just the undo pages
needed for the cursor and incremental edits. Keep the other pages available
from that same checkpoint. Before undo or redo, check `required_undo_page`
and supply any missing page with `load_undo_page`. Load all remaining pages
before exporting a standalone snapshot or merging concurrent drafts.

## Concurrent saves

With the collaboration feature, `merge_local_snapshot` saves concurrent
branches in a version 6 checkpoint. Both branches reference the same
payloads for shared edits. The saving tab can append its own changes by
updating header bytes 4 through 27 and keeping the version byte. Use
`merge_local_snapshot` again on rollover. Reopening joins both histories.
Start the next save after reopening with a full version 5 checkpoint.

New edits identify only the causal tips they depend on. Peers can still
follow those references back to every prior edit. Local undo groups stay
on the device.

[stratalith-markdown](../stratalith-markdown) handles parsing and serialization.

The [browser adapter](../../browser) calls [wasm](../stratalith-wasm). Wasm converts
presentation rules from [view](../stratalith-view) into CSS for the editor.

Run `task test:stratalith` from the workspace root for Rust tests and
`task web:test` for browser editing tests.
