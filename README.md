# Stratalith

Stratalith is a Rust engine for WYSIWYG Markdown editing.

![Editing a shared list in the browser and GPUI editors](docs/media/web-and-gpui.gif)

[Try the browser editor](https://mikecat1024.github.io/stratalith/)

## Workspace

- [Stratalith](crates/stratalith-core) implements WYSIWYG Markdown editing for browser and native hosts.
- [Deltalith](crates/deltalith-protocol) provides replicated text, synchronization and a SQLite relay.
- The [WebSocket crates](crates/websocket-protocol) implement RFC 6455 and provide a native client and server.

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

## Use GitHub Flavored Markdown

Both example editors use the [Gfm plugin](crates/stratalith-gfm). It includes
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

## Share a theme

Both examples enable the `theme` feature. Run `task demo` to see the shared
typography, spacing, quote borders, code backgrounds and link colors in both
editors. [Theme::styles](crates/stratalith-view/src/styles.rs) resolves the
styles for each element. GPUI applies them to native elements and the browser
loads nested CSS from Wasm. Each platform measures text and handles input.

The examples also share [Markdown extensions](examples/markdown) for
callouts, wiki links, math, Mermaid and page breaks. The Mermaid preview shows
simple edges as text. The source stays editable.

Syntax registration in [dialect](examples/markdown/src/lib.rs) works on its own.
For shared styling, implement [`BlockPresentation` or `InlinePresentation`](crates/stratalith-view/src/extensions.rs)
alongside the syntax or on a separate type. Collect the rules in
[`examples/markdown::styles`](examples/markdown/src/lib.rs). A
[`Rule`](crates/stratalith-view/src/extensions.rs) matches an extension ID,
an optional exact data value and an optional part such as a table header.
The last matching rule wins. GPUI resolves the rules during rendering.
Wasm compiles the same rules to CSS. The browser marks extension roots
automatically. Use `markExtension(element, node, part)` for named parts
created by a custom renderer.

Rust hosts can customize `stratalith_view::Theme` with struct update syntax
from `stratalith_view::PLAIN`. The `theme` Cargo feature adds
`stratalith_view::THEME`. Enable it on `stratalith-wasm` to include
the theme in the browser build. By default, `mountEditor` applies the bundled
theme when available. Pass `theme: false` to opt out or supply trusted nested
CSS such as `theme: "font-size: 18px; & h1 { font-size: 32px; }"`.

## Embed the editor

The [browser adapter](browser/src/index.ts) and
[GPUI example](examples/gpui) show how to bind platform input. The
[editor core](crates/stratalith-core) supports shared sessions with the `collaboration` feature.
The root Cargo workspace has no third-party crate dependencies, even with all features enabled.
The browser uses `Intl.Segmenter` for grapheme and word navigation. The GPUI example
uses `unicode-segmentation` in the separate [examples workspace](examples/Cargo.toml).
Use [stratalith-markdown](crates/stratalith-markdown) for Markdown I/O.
The [relay](crates/deltalith-relay) and [two-replica demo](crates/deltalith-relay/examples/sync_editors)
show how to exchange edits over WebSocket.
