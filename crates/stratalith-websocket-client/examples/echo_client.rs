use std::error::Error;
use std::io;
use stratalith_websocket_client::{Limits, Message, OpeningHandshakeRequest, connect};

fn main() -> Result<(), Box<dyn Error>> {
    let mut args = std::env::args().skip(1);
    let authority = args.next().unwrap_or_else(|| "127.0.0.1:9001".into());
    let path = args.next().unwrap_or_else(|| "/".into());
    let text = args.next().unwrap_or_else(|| "Hello".into());
    let request = OpeningHandshakeRequest::new(&authority, &path)?;
    let mut client = connect(&authority, request, Limits::default())?;
    let outgoing = Message::Text(text);
    client.sender().send(&outgoing)?;
    let echo = client
        .next()
        .transpose()?
        .ok_or_else(|| io::Error::from(io::ErrorKind::UnexpectedEof))?;
    client.close()?;
    if echo != outgoing {
        return Err(
            io::Error::new(io::ErrorKind::InvalidData, "peer did not echo the message").into(),
        );
    }
    println!("{echo:?}");
    Ok(())
}
