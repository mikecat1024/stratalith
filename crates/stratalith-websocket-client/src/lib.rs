//! Blocking WebSocket client for native applications. Pass the TCP destination
//! separately from the HTTP authority and resource. For `wss`, connect to the
//! local end of a TLS tunnel configured to verify the remote host and certificate,
//! and use the remote authority in the opening request.
//! With the Server's `echo` example running on its default port, run
//! `cargo run -p stratalith-websocket-client --example echo_client` for a round trip.

#![forbid(unsafe_code)]

mod transport;

use std::fs::File;
use std::io::{self, Read};
use std::net::{TcpStream, ToSocketAddrs};
use std::sync::{Arc, Mutex, Weak};
use std::time::{Duration, Instant};
use stratalith_websocket::{
    Client, ClientHandshakeProgress, ClientOpeningHandshake, Endpoint, Event, Open, ReceiveProgress,
};
pub use stratalith_websocket::{Limits, Message, OpeningHandshakeRequest};
use transport::{Input, MaskingKeys, Transport};

const OPENING_TIMEOUT: Duration = Duration::from_secs(10);
const CLOSING_TIMEOUT: Duration = Duration::from_secs(5);

#[cfg(any(target_os = "linux", target_os = "macos"))]
fn random_source() -> io::Result<File> {
    File::open("/dev/urandom")
}

#[cfg(not(any(target_os = "linux", target_os = "macos")))]
fn random_source() -> io::Result<File> {
    Err(io::Error::new(
        io::ErrorKind::Unsupported,
        "WebSocket client supports macOS and Linux",
    ))
}

/// Opens a TCP connection and validates the WebSocket upgrade before returning.
/// On macOS and Linux, reads the nonce and frame masking keys from `/dev/urandom`.
/// Other platforms return [`io::ErrorKind::Unsupported`] before any network I/O.
/// The opening handshake has a 10-second deadline after TCP connects.
///
/// ```
/// # if !cfg!(any(target_os = "macos", target_os = "linux")) { return Ok(()); }
/// use std::{net::TcpListener, thread};
/// use stratalith_websocket_client::{connect, Limits, Message, OpeningHandshakeRequest};
/// let listener = TcpListener::bind(("127.0.0.1", 0))?;
/// let addr = listener.local_addr()?;
/// let server = thread::spawn(move || stratalith_websocket_server::accept(&listener, Limits::default(),
///     |peer| peer.sender().send(&Message::Text("welcome".into())))?.join().unwrap());
/// let request = OpeningHandshakeRequest::new(&addr.to_string(), "/chat")?;
///
/// let mut client = connect(addr, request, Limits::default())?;
/// let greeting = client.next().transpose()?;
/// client.close()?;
///
/// assert_eq!(greeting, Some(Message::Text("welcome".into())));
/// server.join().unwrap()?;
/// # Ok::<(), Box<dyn std::error::Error>>(())
/// ```
pub fn connect(
    address: impl ToSocketAddrs,
    request: OpeningHandshakeRequest,
    limits: Limits,
) -> io::Result<Connection> {
    let mut random = random_source()?;
    let mut nonce = [0; 16];
    random.read_exact(&mut nonce)?;
    let transport = Transport::new(TcpStream::connect(address)?)?;
    let deadline = Instant::now() + OPENING_TIMEOUT;
    let mut output = Vec::new();
    let mut opening = ClientOpeningHandshake::start(
        request,
        nonce,
        transport.masking_keys(random),
        limits,
        &mut output,
    );
    transport.write(&output)?;
    let mut input = Input::default();
    let endpoint = loop {
        input.read_more(&transport, Some(deadline))?;
        match input
            .parse(|bytes| opening.receive(bytes))
            .map_err(|error| io::Error::new(io::ErrorKind::InvalidData, error))?
        {
            ClientHandshakeProgress::Established(endpoint) => break endpoint,
            ClientHandshakeProgress::Incomplete(next) => opening = next,
        }
    };
    transport.clear_read_timeout()?;
    Ok(Connection {
        peer: Arc::new(Peer {
            transport,
            state: Mutex::new(State::Open(endpoint)),
        }),
        input,
    })
}

type OpenEndpoint = Endpoint<Client<MaskingKeys>, Open>;

struct Peer {
    transport: Transport,
    state: Mutex<State>,
}

enum State {
    Open(OpenEndpoint),
    SendFailed(io::ErrorKind),
    Closed,
}

impl State {
    fn take_open(&mut self) -> io::Result<Option<OpenEndpoint>> {
        match std::mem::replace(self, Self::Closed) {
            Self::Open(endpoint) => Ok(Some(endpoint)),
            Self::SendFailed(kind) => Err(kind.into()),
            Self::Closed => Ok(None),
        }
    }
}

/// An upgraded connection. Iteration yields complete messages, ends on a peer
/// Close, and yields one error on transport, protocol, or masking failure.
/// A separate sender can write while this connection blocks waiting for input.
/// Dropping the connection releases the socket. Use [`Self::close`] to close gracefully.
pub struct Connection {
    peer: Arc<Peer>,
    input: Input,
}

impl Connection {
    /// The handle may be sent to another thread. It expires when the connection closes.
    ///
    /// ```
    /// # if !cfg!(any(target_os = "macos", target_os = "linux")) { return Ok(()); }
    /// # use std::{io, net::TcpListener, thread};
    /// # use stratalith_websocket_client::*;
    /// # let listener = TcpListener::bind(("127.0.0.1", 0))?;
    /// # let addr = listener.local_addr()?;
    /// # let server = thread::spawn(move || stratalith_websocket_server::accept(&listener, Limits::default(), |_| Ok(()))?.join().unwrap());
    /// # let client = connect(addr, OpeningHandshakeRequest::new(&addr.to_string(), "/")?, Limits::default())?;
    ///
    /// let sender = client.sender();
    /// client.close()?;
    /// let result = sender.send(&Message::Binary(vec![1]));
    ///
    /// assert_eq!(result.unwrap_err().kind(), io::ErrorKind::NotConnected);
    /// # server.join().unwrap()?;
    /// # Ok::<(), Box<dyn std::error::Error>>(())
    /// ```
    pub fn sender(&self) -> Sender {
        Sender(Arc::downgrade(&self.peer))
    }

    /// Initiates a Close and waits up to five seconds for the peer to reply.
    /// Consumes the connection and invalidates its senders even on failure.
    ///
    /// ```
    /// # if !cfg!(any(target_os = "macos", target_os = "linux")) { return Ok(()); }
    /// # use std::{io, net::TcpListener, thread};
    /// # use stratalith_websocket_client::*;
    /// # let listener = TcpListener::bind(("127.0.0.1", 0))?;
    /// # let addr = listener.local_addr()?;
    /// # let server = thread::spawn(move || stratalith_websocket_server::accept(&listener, Limits::default(), |peer| { assert!(peer.next().is_none()); Ok(()) })?.join().unwrap());
    /// # let client = connect(addr, OpeningHandshakeRequest::new(&addr.to_string(), "/")?, Limits::default())?;
    ///
    /// let result = client.close();
    ///
    /// result.unwrap();
    /// # server.join().unwrap()?;
    /// # Ok::<(), Box<dyn std::error::Error>>(())
    /// ```
    pub fn close(mut self) -> io::Result<()> {
        let Some(endpoint) = self.peer.state.lock().unwrap().take_open()? else {
            return Ok(());
        };
        let transport = &self.peer.transport;
        let mut reply = Vec::new();
        let mut closing = endpoint
            .close(None, &mut reply)
            .map_err(|error| io::Error::other(error.error))?;
        transport.write(&reply)?;
        let deadline = Instant::now() + CLOSING_TIMEOUT;
        loop {
            match self
                .input
                .receive(transport, |bytes, reply| closing.receive(bytes, reply))?
            {
                ReceiveProgress::Incomplete(endpoint) => {
                    closing = endpoint;
                    self.input.read_more(transport, Some(deadline))?;
                }
                ReceiveProgress::Event { endpoint, .. } => closing = endpoint,
                ReceiveProgress::ClosingHandshakeComplete(_) => {
                    return transport.wait_for_server_close(deadline);
                }
            }
        }
    }

    fn receive(&mut self) -> io::Result<Option<Message>> {
        let transport = &self.peer.transport;
        loop {
            let mut state = self.peer.state.lock().unwrap();
            let Some(endpoint) = state.take_open()? else {
                return Ok(None);
            };
            match self
                .input
                .receive(transport, |bytes, reply| endpoint.receive(bytes, reply))?
            {
                ReceiveProgress::Incomplete(endpoint) => {
                    *state = State::Open(endpoint);
                    drop(state);
                    self.input.read_more(transport, None)?;
                }
                ReceiveProgress::Event { endpoint, event } => {
                    *state = State::Open(endpoint);
                    if let Event::Message(message) = event {
                        return Ok(Some(message));
                    }
                }
                ReceiveProgress::ClosingHandshakeComplete(_) => {
                    drop(state);
                    transport.wait_for_server_close(Instant::now() + CLOSING_TIMEOUT)?;
                    transport.shutdown();
                    return Ok(None);
                }
            }
        }
    }
}

impl Iterator for Connection {
    type Item = io::Result<Message>;

    fn next(&mut self) -> Option<Self::Item> {
        let result = self.receive();
        if result.is_err() {
            *self.peer.state.lock().unwrap() = State::Closed;
            self.peer.transport.shutdown();
        }
        result.transpose()
    }
}

impl Drop for Connection {
    fn drop(&mut self) {
        self.peer.transport.shutdown();
    }
}

#[derive(Clone)]
pub struct Sender(Weak<Peer>);

impl Sender {
    /// Writes a text or binary message. Concurrent sends and protocol replies
    /// share wire order. A failed write terminates the connection because some
    /// bytes of the frame may already have reached the peer.
    ///
    /// ```
    /// # if !cfg!(any(target_os = "macos", target_os = "linux")) { return Ok(()); }
    /// # use std::{io, net::TcpListener, thread};
    /// # use stratalith_websocket_client::*;
    /// # let listener = TcpListener::bind(("127.0.0.1", 0))?;
    /// # let addr = listener.local_addr()?;
    /// # let server = thread::spawn(move || stratalith_websocket_server::accept(&listener, Limits::default(), |peer| {
    /// #     let sender = peer.sender(); for message in peer { sender.send(&message?)?; } Ok(())
    /// # })?.join().unwrap());
    /// # let mut client = connect(addr, OpeningHandshakeRequest::new(&addr.to_string(), "/")?, Limits::default())?;
    /// let message = Message::Binary(vec![0, 255]);
    ///
    /// client.sender().send(&message)?;
    /// let echo = client.next().transpose()?;
    ///
    /// assert_eq!(echo, Some(message));
    /// # client.close()?;
    /// # server.join().unwrap()?;
    /// # Ok::<(), Box<dyn std::error::Error>>(())
    /// ```
    pub fn send(&self, message: &Message) -> io::Result<()> {
        let peer = self.0.upgrade().ok_or(io::ErrorKind::NotConnected)?;
        let mut state = peer.state.lock().unwrap();
        let State::Open(endpoint) = &mut *state else {
            return Err(io::ErrorKind::NotConnected.into());
        };
        let mut frame = Vec::new();
        endpoint.send_message(message, &mut frame);
        if let Err(error) = peer.transport.write(&frame) {
            *state = State::SendFailed(error.kind());
            peer.transport.shutdown();
            return Err(error);
        }
        Ok(())
    }
}

#[cfg(all(test, not(any(target_os = "linux", target_os = "macos"))))]
mod tests {
    use super::*;

    #[test]
    fn unsupported_platform_is_reported_before_address_resolution() {
        let request = OpeningHandshakeRequest::new("localhost", "/").unwrap();

        let result = connect("invalid socket address", request, Limits::default());

        assert_eq!(result.err().unwrap().kind(), io::ErrorKind::Unsupported);
    }
}
