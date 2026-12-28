# Fluxlith

[fluxlith](crates/fluxlith) implements RFC 6455 in a `no_std` crate. The caller owns
the buffers and drives I/O. Use [fluxlith-client](crates/fluxlith-client) to open a native connection
or [fluxlith-server](crates/fluxlith-server) to accept connections. Neither requires the editor or
the sync protocol.

Run `task test:fluxlith` from the workspace root.
