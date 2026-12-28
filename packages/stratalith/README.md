# Stratalith editor

Start with [stratalith](crates/api) to embed the editor in Rust.
[core](crates/core) applies editing commands to the [document](crates/document) model
and uses [replica](../deltalith/crates/replica) for text edits and undo.
[markdown](crates/markdown) handles parsing and serialization.

The [browser adapter](browser) calls [wasm](crates/wasm). It shares presentation
rules from [view](crates/view) with the [GPUI example](../../examples/gpui).

Run `task test:stratalith` from the workspace root for Rust tests and
`task web:test` for browser editing tests.
