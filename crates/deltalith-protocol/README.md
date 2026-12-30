# Deltalith

[crdt](../deltalith-crdt) provides clocks and replicated data types. [replica](../deltalith-replica)
uses them for replicated text and selective undo. [deltalith-protocol](src/lib.rs) exchanges
deltas across reconnects and [store](../deltalith-store) keeps the history in memory
or SQLite.

The [deltalith-relay](../deltalith-relay) connects the sync protocol to a WebSocket server. It
stores and forwards deltas without interpreting the document. Run
`cargo run -p deltalith-relay` from the workspace root to listen on
`127.0.0.1:9001` and store edits in `sync.sqlite3`. In another terminal,
run `cargo run -p deltalith-relay --example sync_editors` to exchange edits
between two clients.

For a large history, use `Session::with_archive` to read payloads from the
replica on demand. Send a new subscription on every connection. Use
`Relay::route_page` for replay and `Session::backfill_page` for missing
uploads. If the transport stalls, keep the IDs of new edits in an
`UploadQueue` and call `Session::upload_page` when it can send again.
Each upload page holds up to 256 consecutive deltas from one writer
and up to 1 MiB of payloads. A larger delta travels alone.

The memory and SQLite stores commit a batch atomically. Custom stores
must implement `DeltaStore::put_batch` to accept batches. The default
rejects them before writing any rows.

Run `task test:deltalith` to test the libraries and relay.
