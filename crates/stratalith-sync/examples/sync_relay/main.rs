mod compact;
mod connection;

use connection::accept_peer;
use std::{
    io,
    net::TcpListener,
    path::PathBuf,
    sync::{Arc, Mutex},
};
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
    let routes = Arc::new(Mutex::new(Relay::with_store(store)));
    let listener = TcpListener::bind(addr)?;
    eprintln!(
        "Listening on ws://{} using {}",
        listener.local_addr()?,
        path.display()
    );
    for peer in 0.. {
        accept_peer(&listener, peer, routes.clone())?;
    }
    Ok(())
}
