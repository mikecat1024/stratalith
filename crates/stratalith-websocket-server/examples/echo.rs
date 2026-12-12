use std::io;
use std::net::TcpListener;
use stratalith_websocket_server::Limits;
#[cfg(not(target_os = "linux"))]
use stratalith_websocket_server::{Connection, accept};

#[cfg(not(target_os = "linux"))]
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
    serve(listener)
}

#[cfg(target_os = "linux")]
fn serve(listener: TcpListener) -> io::Result<()> {
    use stratalith_websocket_server::reactor::{Event, Reactor};
    let limits = Limits::default();
    let mut server = Reactor::new(listener, limits, limits.max_message_size + 10)?;
    loop {
        if let Event::Message(peer, message) = server.next_event()? {
            let _ = server.send(peer, &message);
        }
    }
}

#[cfg(not(target_os = "linux"))]
fn serve(listener: TcpListener) -> io::Result<()> {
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
