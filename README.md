# Stratalith

Stratalith is a Rust engine for WYSIWYG Markdown editing.

[Try the browser editor](https://mikecat1024.github.io/stratalith/) without
an account. The public editor saves your notes in this browser on this device.
Before clearing site data or switching devices, [download a backup](#back-up-and-recover-notes).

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

## Write in the browser

Choose **New note** and start typing. Type `#` and a space to start a title,
or `/` on an empty line to insert a heading, list or table. The sidebar uses
the first level-one heading as the title, falling back to the opening text.
Reloading the tab reopens the last note you viewed there. If the saved
revision still matches, the editor restores your selection and scroll position.

On a phone, open **Note actions** (•••) for **Writing preferences**,
**Version history**, **Markdown source** and **Export Markdown**.
Preferences include English and Japanese, text size, fonts and color scheme.

- **Find a note.** Search titles and saved text in the sidebar. Choose a
  matching passage to jump to it. Use **Pin note** to keep a note at the top.
- **Link notes.** Type `[[Tide times]]` and follow the link to open or create
  that note. Links match titles, so update the link if you rename its target.
  Use the back arrow to return to your place.
- **Format text.** Select text to reveal the toolbar. Use Cmd+B, Cmd+I and
  Cmd+E for bold, italic and inline code. Cmd+K edits the link at the
  cursor or adds a link to selected text. With the cursor outside a link and no
  selection, it opens search. Use Ctrl in place of Cmd on Windows and Linux.
- **Import Markdown.** Drop a UTF-8 `.md` or `.markdown` file onto the page,
  or choose **Import Markdown** (Cmd+O or Ctrl+O). The local editor opens
  one file up to 2 MiB as a new note. Keep the original file because
  formatting can change on export. To load a remote image, choose the
  button showing its host.

Type `>` followed by a space at the start of a paragraph to quote it.
Drag a list item's handle up or down to reorder it, right to nest it under
the previous item, or left to lift it one level. Drop it between other
blocks to start a separate list. Its children move with it.

Hover over a table or tap a cell to add rows along the bottom edge and
columns along the right edge. Use **Markdown source** to
switch between the visual editor and the read-only Markdown text.

### Back up and recover notes

Wait for **Saved locally** before closing a note. If a save fails, keep the
tab open and choose **Retry save** or **Download a copy**. If another tab
removes a note with unsaved edits, choose **Open unsaved note** and save it
as a new note or download the draft before leaving.

If a note contains extra blank paragraphs, **Export as shown** keeps the
blank lines in the file. A Markdown reader may collapse them when you reopen
it. **Download a copy** during a save failure writes the available Markdown
or, if that fails, plain text. Check the file before closing the tab.

| What you want to keep | What to do |
| --- | --- |
| The current text of one note | Choose **Export Markdown** (Cmd+S or Ctrl+S) to download a separate `.md` file without edit history. |
| A deleted note and its history | Choose **Undo** after deletion or open **Trash** and choose **Restore**. **Delete forever** removes the local note and its versions. |
| All active local notes | Open **Storage & backups** and choose **Download backup**. The `.stratalith` file includes pins, edit history, deleted passages and named versions. It excludes notes in Trash. |

**Backups are unencrypted.** Store them somewhere private. In the destination
browser, open **Storage & backups** and select **Choose backup**. For a file
with several notes, check the notes to add or choose **Select all**. Filter by
title or excerpt to find a note. Checked notes stay selected across searches.
Review the total before adding them. Restoring adds new copies and leaves
existing notes intact. Each backup can contain up to 10,000 notes and 128 MiB.

To work offline, first open the public editor online. Check **Storage & backups**
for the message “You can open and edit notes offline.” Reopen the same
address in the same browser profile. If an update is waiting, save your
work and close all editor tabs to finish updating.

### Optional local suggestions

Open **Local suggestions** in the header. Enabling suggestions requires
WebGPU and HTTPS or localhost. The first download of Gemma 3 1B is about
900 MB. Suggestions run on the device. The editor downloads the model and
runtime separately from the offline editor.

Leave **Load on startup** off to try suggestions in one tab. With
**Manual suggestions** enabled, choose **Suggest** or press Alt+/
(Option+/ on macOS) to request a suggestion at the end of a paragraph or in a
table cell. Tap a suggestion or press Tab to insert it. Press Esc to
dismiss it. Undo removes the accepted suggestion in one step.
Choose **Turn off** to unload the model and keep editing.

### Review and restore earlier versions

Open **Version history**. Use the slider or arrows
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
  you change the title.

Named versions stay in this browser. Moving a local note to Trash preserves
them. Deleting just a named version leaves the note and its edit
history intact. In the shared demo, other writers receive restored edits
when sync is on.

### Storage and sync

Every browser session saves the selection and CRDT operations to IndexedDB.
In the synced demo, use **Pause sync** to keep editing locally and **Resume sync**
to exchange missing operations. The pause survives a reload. After a network
interruption the editor reconnects automatically. Each relay URL has its own
notebook, separate from notes created without a relay. New clients start on
the same shared note. The sidebar list stays on each client. Deleting a
demo note removes its local history and leaves the relay copy intact.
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

Run `task --list` for build and test commands.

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
