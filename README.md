# Stratalith

Stratalith is a Rust engine for WYSIWYG Markdown editing.

[Try the browser editor](https://mikecat1024.github.io/stratalith/)

## Workspace

- [Stratalith](crates/stratalith-core) implements WYSIWYG Markdown editing for browser and native hosts.
- [Deltalith](crates/deltalith-protocol) provides replicated text, synchronization and a SQLite relay.
- The [WebSocket crates](crates/websocket-protocol) implement RFC 6455 and provide a native client and server.

## Run the web editor

With Task, rustup and Node.js 24 or later, install the Wasm target with
`rustup target add wasm32-unknown-unknown`. Run `task web:run` and open
<http://localhost:8081>. To reopen a draft from port 8080, run
`task web:run PORT=8080` and open it with the hostname you used before.

With Docker Compose installed, run `task demo` and open
<http://127.0.0.1:8080> in two browser windows. Wait for **Shared document · Connected**
in both windows, then type in either one. Run `docker compose down` to stop the demo.

Use **New note** to start a document and the sidebar to reopen earlier notes.
The first level-one heading becomes the note's label. The note list is stored
on each client. In the synced demo, edits to each note are stored in the
relay's SQLite database, and both clients start on the same shared note.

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
[editor core](crates/stratalith-core) supports shared sessions with the `collaboration` feature.
Both Cargo workspaces build without third-party crates, even with all features enabled.
Use [stratalith-markdown](crates/stratalith-markdown) for Markdown I/O.
The [relay](crates/deltalith-relay) and [two-replica demo](crates/deltalith-relay/examples/sync_editors)
show how to exchange edits over WebSocket.
