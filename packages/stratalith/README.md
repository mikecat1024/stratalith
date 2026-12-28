# Stratalith editor

Start with [stratalith](crates/stratalith) to embed the editor in Rust.
[core](crates/stratalith-core) applies editing commands to the [document](crates/stratalith-document) model
and uses [replica](../deltalith/crates/deltalith-replica) for text edits and undo.
[markdown](crates/stratalith-markdown) handles parsing and serialization.

The [browser adapter](browser) calls [wasm](crates/stratalith-wasm). It shares presentation
rules from [view](crates/stratalith-view) with the [GPUI example](../../examples/gpui).

Run `task test:stratalith` from the workspace root for Rust tests and
`task web:test` for browser editing tests.
