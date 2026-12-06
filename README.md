# Stratalith

Stratalith is a portable, zero-dependency Rust engine for WYSIWYG Markdown editing.

![The browser and native GPUI editors indent the same list item, add another item, and outdent it.](docs/media/web-and-gpui.gif)

[Try the Markdown editor in your browser](https://mikecat1024.github.io/stratalith/)

- Portable. The [browser example](example/web) runs the engine as a single WebAssembly module. The [GPUI example](example/gpui) embeds the same engine natively.
- Zero dependencies. The editor core and Markdown implementation use no external crates at runtime.
- CommonMark support. The Markdown parser passes all 652 examples in the [CommonMark 0.31.2 specification](https://spec.commonmark.org/0.31.2/).

See [Editor input bindings](docs/input-bindings.md) for recommended shortcuts, their Rust commands, and the input handled by the browser adapter.

Both examples automatically save a local draft after each edit. The browser uses IndexedDB for the current site. The GPUI app uses its application data directory. Opening the editor again restores the document and the selection from the last edit and starts a fresh undo history. Choose **Export Markdown** or press Command+S (Ctrl+S on Windows and Linux) to write a separate `.md` file.

Run `task web:run`, then open the standalone editor at <http://localhost:8081>. To reopen a browser draft saved on port 8080, run `task web:run PORT=8080` when that port is free and open the editor with the same hostname you used before.

## Try the editors side by side

With Task, rustup, Node.js 24 or later, and Docker Compose installed, run this from the repository root.

```sh
task demo
```

The task installs the `wasm32-unknown-unknown` target if needed and builds the shared web editor into `target/example-sync` on your machine. Compose starts nginx to serve those files and the sync relay to exchange edits. Cargo opens the native **Stratalith · Shared document** window.

Open <http://127.0.0.1:8080> and look for **Shared document · Connected** in both editors. Type in either window to edit the same document. The relay stores its history in the `relay-data` volume and replays it when an editor rejoins.

Previously saved local drafts are available at <http://127.0.0.1:8080/index.html> and through `task gpui:run`. If the relay disconnects, keep the shared window open until it reconnects so it can upload pending edits.

Close the GPUI window when you finish. Run `docker compose down` to stop the web editor and relay.

With Chrome and uv installed, run `task demo:test` to verify edits in both directions and replay after a browser reload. The test starts its own relay with a temporary database.

## Choose editor features

Rust applications can depend on the `stratalith` crate at `crates/stratalith`. With no features, it provides editing, selection, undo/redo, and local draft snapshots. All configurations apply edits through the same replica.

| Cargo features | Additional functionality |
| --- | --- |
| `markdown` | Parse, paste, and serialize Markdown through `stratalith::markdown`. |
| `sync` | Start a document session with `stratalith::sync::share`, publish edits with `sync::execute`, and exchange missing operations after reconnecting. The host chooses the transport. |
| `markdown`, `sync` | Edit Markdown and synchronize the same document. |

This dependency enables both features in a workspace member's `Cargo.toml`.

```toml
[dependencies]
stratalith = { workspace = true, features = ["markdown", "sync"] }
```

The standalone GPUI example uses `markdown` alone. The shared demo enables its `sync` feature and passes the relay address with `--relay HOST:PORT`. The browser demo builds a local Markdown editor by default. Run `task web:build:sync` to build its Wasm module with operation exchange enabled. Pass that module to `mountEditor` to use `editor.sharing.startSharing`, `operation`, and `applyRemote`. SQLite persistence and native WebSocket transports are separate choices for hosts and relays.

## Run a local sync relay

The native relay stores delta history in a SQLite file. On macOS it links to the system SQLite library. On Linux the build uses a C compiler and archiver for the epoll adapter, and links to SQLite (install `build-essential` and `libsqlite3-dev` on Debian or Ubuntu).

```sh
cargo run --locked -p stratalith-sync --example sync_relay -- 127.0.0.1:9001 ./sync.sqlite3
```

Run the editor demonstration in another terminal. Each run creates a fresh sync target.

```sh
cargo run --locked -p stratalith-sync --example sync_editors
```

Restart the relay with the same file to resume synchronization. When a replica subscribes to its original target, the relay reads that target's committed history and the two sides exchange their missing deltas. A publisher receives `Message::Persisted` after its delta commits. If the confirmation is lost, sending the same ID and bytes again returns the confirmation.

The `stratalith-store` crate defines the async `DeltaStore` contract. The `sqlite` feature enables the native adapter. Run its persistence and interrupted-write tests independently with `cargo test --locked -p stratalith-store --features sqlite`.

### Run the Linux epoll server on macOS

From the repository root, start the Linux relay with Docker Compose. Connect the editor demonstration above to `127.0.0.1:9001`. The `relay-data` volume keeps the SQLite history between runs.

```sh
docker compose up --build -d relay
cargo run --locked -p stratalith-sync --example sync_editors
docker compose down
```

On Linux the relay starts one epoll worker per available CPU. Pass a positive worker count after the database path to override it. For example, `sync_relay 127.0.0.1:9001 ./sync.sqlite3 1` runs the same server on one thread. The echo example uses a single epoll loop.

The first worker distributes accepted sockets round-robin. Each connection stays on its owning worker until it closes. The relay hashes the target ID to select the worker that handles subscriptions, history reads and live updates for that target. Each worker opens its own SQLite connection to the same file, so a restart can use a different worker count. SQLite serializes write transactions on the file.

While a request runs on another worker, the connection owner pauses input for that peer and continues serving its other sockets. This preserves frame order through a pipelined Close. Each worker can have up to 16 sync requests in flight and eight socket handoffs or outgoing deliveries awaiting acknowledgement. Workers continue processing incoming deliveries while waiting for a slot.

Each example allows 16 MiB per incoming message and 16 MiB plus 10 bytes of queued output per peer. When a recipient exhausts its queue, the server flushes previously accepted frames before disconnecting it. A write that makes no progress for 10 seconds expires. A sync client can reconnect and request its missing deltas.

Use the same Linux image to run the wire and sync tests, or to measure the echo transport independently of SQLite.

```sh
docker compose build relay
docker compose run --rm relay cargo test --locked -p stratalith-websocket-server -p stratalith-sync
docker compose run --rm relay python3 example/epoll/benchmark_echo.py --clients 1024 --rounds 40 --cycles 5
```

Each cycle opens the requested number of WebSockets, exchanges one 16-byte binary message per client per round, verifies every echo, then closes all connections. The benchmark reports completed round trips per second and client-observed p50 and p99 latency. Linux `/proc` supplies the echo process's CPU usage (100% is one core), RSS, peak RSS, thread count and FD count. The benchmark checks for a single server thread and verifies that the FD count returns to baseline after each cycle. Compare idle RSS across cycles to see whether retained memory keeps growing.

### Compare sync throughput across CPU counts

```sh
docker compose build relay
docker compose run --rm relay python3 example/epoll/benchmark_sync.py --workers 1 2 --pairs 32 --history 512 --rounds 256
```

The benchmark restricts the relay to the requested number of logical CPUs and starts one worker per CPU. It measures how many clients complete the WebSocket handshake and subscribe per second. Each pair shares a distinct target. The publish phase checks the durable confirmation and live delivery of every delta. The replay phase repeatedly requests the last missing delta from each target's history and checks the reply. Each run starts with a fresh database and reports operations per second, relay CPU utilization during sync and speedup over the single-worker run. The loopback clients share the machine with the relay.

### Compact a target

Pass the target's 16-byte ID as 32 hexadecimal digits. Replace the example ID below with your target. The relay command packs document operations by writer and preserves their exact bytes for replay, including dependencies and selective undo.

```sh
cargo run --locked -p stratalith-sync --example sync_relay -- compact ./sync.sqlite3 01010101010101010101010101010101
```

Applications can pass their CRDT's policy to `SqliteStore::compact`. For targets owned by the example LWW register, the following command also removes superseded writes from replay. An offline replica receives the winning write and uploads its outstanding changes. To check retries, the store keeps a packed receipt for each retired ID. Payloads under 32 bytes fit inline. Larger payloads are replaced by their SHA-256 digests.

```sh
cargo run --locked -p stratalith-sync --example register -- compact ./sync.sqlite3 01010101010101010101010101010101
```

Compaction takes a SQLite write lock while replacing a target's rows. It then runs `VACUUM` if the database has free pages. Existing version 1 databases upgrade on open.
