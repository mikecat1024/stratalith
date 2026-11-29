mod compact;
mod connection;

use std::{io, net::TcpListener, path::PathBuf};
use stratalith_store::SqliteStore;
use stratalith_sync::Relay;

fn main() -> io::Result<()> {
    let mut args = std::env::args_os().skip(1);
    let first = args.next();
    if first.as_deref() == Some(std::ffi::OsStr::new("compact")) {
        // This relay accepts opaque CRDTs. Every replay payload may still be needed.
        return compact::run(args, |_| Default::default());
    }
    let addr = first
        .map(|addr| {
            addr.into_string()
                .map_err(|_| io::Error::new(io::ErrorKind::InvalidInput, "invalid listen address"))
        })
        .transpose()?
        .unwrap_or_else(|| "127.0.0.1:9001".into());
    let path = args
        .next()
        .map(PathBuf::from)
        .unwrap_or_else(|| "sync.sqlite3".into());
    if args.next().is_some() {
        return Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            "usage: sync_relay [listen-address] [database-path]",
        ));
    }
    let store = SqliteStore::open(&path)?;
    let listener = TcpListener::bind(addr)?;
    eprintln!(
        "Listening on ws://{} using {}",
        listener.local_addr()?,
        path.display()
    );
    serve(listener, store)
}

#[cfg(target_os = "linux")]
fn serve(listener: TcpListener, store: SqliteStore) -> io::Result<()> {
    use stratalith_websocket_server::{Limits, reactor::Reactor};
    let limits = Limits::default();
    let mut server = Reactor::new(listener, limits, limits.max_message_size + 10)?;
    let mut relay = Relay::with_store(store);
    loop {
        let event = server.next_event()?;
        connection::handle(event, &mut server, &mut relay);
    }
}

#[cfg(not(target_os = "linux"))]
fn serve(listener: TcpListener, store: SqliteStore) -> io::Result<()> {
    use std::sync::{Arc, Mutex};
    let relay = Arc::new(Mutex::new(Relay::with_store(store)));
    for id in 0.. {
        connection::accept_peer(&listener, id, relay.clone())?;
    }
    Ok(())
}
