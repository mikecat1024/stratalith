use std::io;
use std::net::TcpListener;
use stratalith_websocket_server::{Connection, Limits, accept};

fn echo(connection: &mut Connection) -> io::Result<()> {
    let sender = connection.sender();
    for message in connection {
        sender.send(&message?)?;
    }
    Ok(())
}

fn main() -> io::Result<()> {
    let addr = std::env::args()
        .nth(1)
        .unwrap_or_else(|| "127.0.0.1:9001".into());
    let listener = TcpListener::bind(addr)?;
    eprintln!("Listening on ws://{}", listener.local_addr()?);
    loop {
        match accept(&listener, Limits::default(), echo) {
            Ok(_) => {}
            Err(e)
                if matches!(
                    e.kind(),
                    io::ErrorKind::Interrupted
                        | io::ErrorKind::ConnectionAborted
                        | io::ErrorKind::ConnectionReset
                ) =>
            {
                continue;
            }
            Err(e) => return Err(e),
        }
    }
}
