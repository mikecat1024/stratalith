mod connection;

use connection::{Routes, accept_peer};
use std::{io, net::TcpListener};

fn main() -> io::Result<()> {
    let addr = std::env::args()
        .nth(1)
        .unwrap_or_else(|| "127.0.0.1:9001".into());
    let listener = TcpListener::bind(addr)?;
    let routes = Routes::default();
    eprintln!("Listening on ws://{}", listener.local_addr()?);
    for peer in 0.. {
        accept_peer(&listener, peer, routes.clone())?;
    }
    Ok(())
}
