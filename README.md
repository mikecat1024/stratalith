# Stratalith

Stratalith is a cross-platform Rust engine for block editors. The Document
Tree is the source of truth for editing and draft storage. Native and
WebAssembly clients share the editor core. Markdown is an optional import
and export format.

![Editing a shared list in the browser and GPUI editors](docs/media/web-and-gpui.gif)

[Try the browser editor](https://mikecat1024.github.io/stratalith/)

The [verification goals](verification/GOALS.md) define editor correctness
over arbitrary finite operation sequences. See [current coverage](verification/README.md)
for checked Verus contracts, remaining assumptions and native/WASM tests.

## Run the editors

With Task, rustup and Node.js 24 or later, run `task web:run` and open
<http://localhost:8081>. To reopen a draft from port 8080, run
`task web:run PORT=8080` and open it with the hostname you used before.

With Docker Compose installed, run `task demo` and open
<http://127.0.0.1:8080> to edit the same document in the browser and native
GPUI window. Wait for **Shared document · Connected** in both editors. When
finished, close the native window and run `docker compose down`.

Use **New note** to start a document and the sidebar to reopen earlier notes.
The first level-one heading becomes the note's label. The note list is stored
on each client. In the synced demo, edits to each note are stored in the
relay's SQLite database, and both clients start on the same shared note.

Use **Export Markdown** to save a separate Markdown file. Run `task --list`
for build and test commands.

## Embed the editor

The [browser adapter](packages/browser/src/index.ts) and
[GPUI example](example/gpui) show how to bind platform input. The
[Rust crate](crates/stratalith) declares the optional Markdown and sync features.
The [sync examples](crates/stratalith-sync/examples) include a relay and a
two-replica demo.
