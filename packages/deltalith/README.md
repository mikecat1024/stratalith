# Deltalith

[crdt](crates/deltalith-crdt) provides clocks and replicated data types. [replica](crates/deltalith-replica)
uses them for replicated text and selective undo. [deltalith](crates/deltalith) exchanges
deltas across reconnects and [store](crates/deltalith-store) keeps the history in memory
or SQLite.

The [deltalith-relay](crates/deltalith-relay) connects the sync protocol to a WebSocket server. It
stores and forwards deltas without interpreting the document. Run
`cargo run -p deltalith-relay` from the workspace root to listen on
`127.0.0.1:9001` and store edits in `sync.sqlite3`. In another terminal,
run `cargo run -p deltalith-relay --example sync_editors` to exchange edits
between two clients.

Run `task test:deltalith` to test the libraries and relay.
