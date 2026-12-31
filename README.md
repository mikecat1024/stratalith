# Stratalith

Stratalith is a Rust engine for WYSIWYG Markdown editing.

[Try the browser editor](https://mikecat1024.github.io/stratalith/)

## Workspace

- [Stratalith](crates/stratalith-core) implements WYSIWYG Markdown editing for browser and native hosts.
- [Deltalith](crates/deltalith-protocol) provides replicated text, synchronization and a SQLite relay.
- The [WebSocket crates](crates/websocket-protocol) implement RFC 6455 and provide a native client and server.

## Run the web editor

The optional [Cloudflare example](examples/cloudflare) adds private, encrypted sync between browsers.

With Task, rustup, Python 3 and Node.js 24 or later, install the Wasm target with
`rustup target add wasm32-unknown-unknown`. Run `task web:run` and open
<http://localhost:8081>. To reopen a draft from port 8080, run
`task web:run PORT=8080` and open it with the hostname you used before.

With Docker Compose installed, run `task demo` and open
<http://127.0.0.1:8080> in two browser windows. Check the server address
and choose **Join demo** in each window. Anyone with access to that relay
can read and edit the demo note, including its history of deleted text.
Wait for **Shared document · Connected** in both windows, then type in
either one. Choose **Open my notes** to return to the local notebook.
Run `docker compose down` to stop the demo.

Use **New note** to start a document and the sidebar to reopen earlier notes.
Reloading the tab reopens the last note you viewed there. If the saved
revision still matches, the editor restores your selection and scroll position.
The first level-one heading becomes the note's label. The note list is stored
on each client. In the synced demo, edits to each note are stored in the
relay's SQLite database, and new clients start on the same shared note.
Choose **Delete note** in the sidebar to remove a note and its edit history
from this browser. The shared copy stays on the relay. Deleting the last
note opens a blank one.

Type `>` followed by a space at the start of a paragraph to quote it.
Drag a list item's handle up or down to reorder it, right to nest it under
the previous item, or left to lift it one level. Drop it between other
blocks to start a separate list. Its children move with it.

Hover over a table or tap a cell to add rows along the bottom edge and
columns along the right edge. Use **Markdown source** in the header to
switch between the visual editor and the read-only Markdown text.

### Review and restore earlier versions

Open **Version history** (the clock in the header). Use the slider or arrows
to move through edits. **Changes** compares the selected revision with the
current note. **Preview** shows the whole revision. Press Esc to close
version history. In the visual editor you can resume typing where you left off.

- Before a rewrite, choose **Save version** and give the version a name.
  You can save the current note or an earlier revision. Choose a named
  version from the menu above the changes, or choose **Edit history** to
  return to the slider.
- To recover a paragraph or table, use the button beside that change.
  To replace the entire note, choose **Restore version** and confirm.
  Each restore counts as one edit. Press Cmd+Z or Ctrl+Z to undo it.
- In a local notebook, **Open as copy** starts a new note from the selected
  version. The copy has its own history. Its label starts with “Copy” until
  you edit the first level-one heading.

Named versions stay in this browser. Clearing site data or deleting the note
removes them. Deleting just a named version leaves the note and its edit
history intact. In the shared demo, other writers receive restored edits
when sync is on.

### Storage and sync

Every browser session saves the selection and CRDT operations to IndexedDB.
In the synced demo, use **Pause sync** to keep editing locally and **Resume sync**
to exchange missing operations. The pause survives a reload. After a network
interruption the editor reconnects automatically. Each relay URL has its own
notebook, separate from notes created without a relay.
See [Workspaces and account sync](examples/web/workspaces.md) for storage keys
and the proposed sign-in flow.

The browser writes a compressed checkpoint on the first save and after
every 256 new operations. Between checkpoints it appends the latest changes.
IndexedDB stores operations and undo groups in separate pages so each
checkpoint can reuse unchanged pages. To reopen a note, the editor reads
the operation pages in batches, rebuilds the document and applies the latest
changes. It loads older undo pages as you reach them. New edits use a fresh
writer ID. Keeping the full history for undo and offline sync means storage
still grows with use.

When two tabs save the same draft, they share the common part of their
history. Reopen the draft to use the merged undo and redo groups. Version 2
drafts retain their history during migration. Earlier drafts gain undo
history starting with the first new edit.

The relay packs consecutive writes from one writer into SQLite records of
256 operations when the page is complete and each payload fits in 64 KiB.
Late arrivals and larger payloads remain available individually.
On reconnect, the browser and relay exchange missing operations in batches
of up to 256 records. The relay skips decoding complete SQLite pages already
held by the browser. It commits each incoming batch in one transaction.
The relay upgrades SQLite stores to version 4 on open. Back up the database
before upgrading if you need to run an older relay again.

Operation logs can contain deleted text. Sharing an existing replica sends
its history to peers. To share only the visible content, export Markdown.

Use **Export Markdown** to save a separate Markdown file. Run `task --list`
for build and test commands.

## Use GitHub Flavored Markdown

The web editor uses the [Gfm plugin](crates/stratalith-gfm). It includes
CommonMark and adds tables, task list markers, strikethrough and automatic
links for HTTP(S) URLs, www addresses and email addresses.

```rust
use stratalith_markdown::{Markdown, plugins::Gfm};

let md = Markdown::builder().plugin(Gfm).build()?;
let doc = md.parse("- [x] ~~Draft~~")?;
let output = md.serialize(&doc)?;

assert_eq!(output, "- [x] ~~Draft~~\n");
```

The default Cargo features expose `Gfm`. The convenience functions in
`stratalith_markdown` still use CommonMark. Register `Gfm` once on a new
builder, since it already registers `CommonMark`. The editor treats each
task marker and each struck passage as one inline object. Markdown inside
a struck passage stays literal.

### Edit task lists

Type `[]` followed by a space at the start of a paragraph, or choose
`/todo`. Press Enter to continue with an unchecked task. Tab nests it under
the previous item and Shift+Tab moves it up one level. On an empty task,
Enter moves up one level or ends the list at the top level.

Click a checkbox or press Cmd+Enter on macOS or Ctrl+Enter on other platforms
to toggle the current task. Completed labels appear muted and struck through.
Each child keeps its own completion state.

## Customize the editor theme

The web editor enables the `theme` feature. Define editor styles in Rust so
new hosts can reuse them. [Theme::styles](crates/stratalith-view/src/styles.rs)
resolves the styles for each element. Wasm generates nested CSS and the browser
applies it to the editor DOM.

The web example registers [Markdown extensions](examples/markdown) for
callouts, wiki links, math, Mermaid and page breaks. The Mermaid preview shows
simple edges as text. The source stays editable.

Syntax registration in [dialect](examples/markdown/src/lib.rs) works on its own.
For shared styling, implement [`BlockPresentation` or `InlinePresentation`](crates/stratalith-view/src/extensions.rs)
alongside the syntax or on a separate type. Collect the rules in
[`examples/markdown::styles`](examples/markdown/src/lib.rs). A
[`Rule`](crates/stratalith-view/src/extensions.rs) matches an extension ID,
an optional exact data value and an optional part such as a table header.
The last matching rule wins. Wasm compiles the rules to CSS. The browser marks extension roots
automatically. Use `markExtension(element, node, part)` for named parts
created by a custom renderer.

Rust hosts can customize `stratalith_view::Theme` with struct update syntax
from `stratalith_view::PLAIN`. The `theme` Cargo feature adds
`stratalith_view::THEME`. Enable it on `stratalith-wasm` to include
the theme in the browser build. By default, `mountEditor` applies the bundled
theme when available. Pass `theme: false` to opt out or supply trusted nested
CSS such as `theme: "font-size: 18px; & h1 { font-size: 32px; }"`.

## Embed the editor

The [browser adapter](browser/src/index.ts) binds input events and uses
`Intl.Segmenter` for grapheme and word navigation. The
[editor core](crates/stratalith-core) enables `collaboration` by default.
The same Wasm build supports local editing and relay connections. Call
`editor.sharing.joinRelay(target, send)` to attach a transport. Send the
returned handle's `subscribe()` frame on each connection and pass incoming
frames to `receive()`. Call `leave()` to detach without closing the editor.
See the [WebSocket example](examples/web/relay.ts) for how to pause uploads
while the transport buffer is full.
Both Cargo workspaces build without third-party crates, even with all features enabled.
Use [stratalith-markdown](crates/stratalith-markdown) for Markdown I/O.
The [relay](crates/deltalith-relay) and [two-replica demo](crates/deltalith-relay/examples/sync_editors)
show how to exchange edits over WebSocket.
