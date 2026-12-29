# Stratalith editor

Start with [stratalith-core](src/lib.rs) to embed the editor in Rust.
It applies editing commands to the [document](../stratalith-document) model
and uses [replica](../deltalith-replica) for text edits and undo.
Enable `unicode` for grapheme and word navigation and `collaboration` for shared sessions.
[stratalith-markdown](../stratalith-markdown) handles parsing and serialization.

The [browser adapter](../../browser) calls [wasm](../stratalith-wasm). It shares presentation
rules from [view](../stratalith-view) with the [GPUI example](../../examples/gpui).

Run `task test:stratalith` from the workspace root for Rust tests and
`task web:test` for browser editing tests.
