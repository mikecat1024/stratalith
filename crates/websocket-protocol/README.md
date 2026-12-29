# WebSocket

[websocket-protocol](src/lib.rs) implements RFC 6455 in a `no_std` crate. The caller owns
the buffers and drives I/O. Use [websocket-client](../websocket-client) to open a native connection
or [websocket-server](../websocket-server) to accept connections. Neither requires the editor or
the sync protocol.

Run `task test:websocket` from the workspace root.
