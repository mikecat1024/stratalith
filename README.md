# Stratalith

Stratalith is a portable, zero-dependency Rust engine for WYSIWYG Markdown editing.

![The browser and native GPUI editors indent the same list item, add another item, and outdent it.](docs/media/web-and-gpui.gif)

[Try the Markdown editor in your browser](https://mikecat1024.github.io/stratalith/)

- Portable. The [browser example](example/web) runs the engine as a single WebAssembly module. The [GPUI example](example/gpui) embeds the same engine natively.
- Zero dependencies. The editor core and Markdown implementation use no external crates at runtime.
- CommonMark support. The Markdown parser passes all 652 examples in the [CommonMark 0.31.2 specification](https://spec.commonmark.org/0.31.2/).

See [Editor input bindings](docs/input-bindings.md) for recommended shortcuts, their Rust commands, and the input handled by the browser adapter.

## Run a local sync relay

The native relay stores delta history in a SQLite file. On macOS it links to the system SQLite library. On Linux install the SQLite development library (for example, `libsqlite3-dev` on Debian or Ubuntu).

```sh
cargo run --locked -p stratalith-sync --example sync_relay -- 127.0.0.1:9001 ./sync.sqlite3
```

Run the editor demonstration in another terminal. Each run creates a fresh sync target.

```sh
cargo run --locked -p stratalith-sync --example sync_editors
```

Restart the relay with the same file to resume synchronization. When a replica subscribes to its original target, the relay reads that target's committed history and the two sides exchange their missing deltas. A publisher receives `Message::Persisted` after its delta commits. If the confirmation is lost, sending the same ID and bytes again returns the confirmation.

The `stratalith-store` crate defines the async `DeltaStore` contract. The `sqlite` feature enables the native adapter. Run its persistence and interrupted-write tests independently with `cargo test --locked -p stratalith-store --features sqlite`.
