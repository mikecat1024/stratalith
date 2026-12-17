#[path = "../support/compact.rs"]
mod compact;
mod connection;
#[cfg(target_os = "linux")]
mod workers;

use std::{io, net::TcpListener, path::PathBuf};
use stratalith_store::SqliteStore;
#[cfg(not(target_os = "linux"))]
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
    #[cfg(target_os = "linux")]
    let workers = match args.next() {
        None => std::thread::available_parallelism()?.get(),
        Some(arg) => arg
            .to_str()
            .and_then(|s| s.parse::<std::num::NonZeroUsize>().ok())
            .ok_or_else(|| {
                io::Error::new(
                    io::ErrorKind::InvalidInput,
                    "expected a positive worker count",
                )
            })?
            .get(),
    };
    if args.next().is_some() {
        return Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            "unexpected argument after relay configuration",
        ));
    }
    let listener = TcpListener::bind(addr)?;
    #[cfg(target_os = "linux")]
    {
        let address = listener.local_addr()?;
        let pool = workers::Pool::new(
            listener,
            (0..workers)
                .map(|_| SqliteStore::open(&path))
                .collect::<io::Result<_>>()?,
        )?;
        eprintln!(
            "Listening on ws://{address} using {} ({workers} workers)",
            path.display()
        );
        pool.run()
    }
    #[cfg(not(target_os = "linux"))]
    serve(listener, &path)
}

#[cfg(not(target_os = "linux"))]
fn serve(listener: TcpListener, path: &std::path::Path) -> io::Result<()> {
    let store = SqliteStore::open(path)?;
    eprintln!(
        "Listening on ws://{} using {}",
        listener.local_addr()?,
        path.display()
    );
    use std::sync::{Arc, Mutex};
    let relay = Arc::new(Mutex::new(Relay::with_store(store)));
    for id in 0.. {
        connection::accept_peer(&listener, id, relay.clone())?;
    }
    Ok(())
}
