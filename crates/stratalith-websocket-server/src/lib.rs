//! TCP server for the Stratalith WebSocket protocol engine. Linux hosts can
//! drive all peers on the calling thread with the `reactor` module.
//! A reverse proxy can terminate TLS and forward the HTTP upgrade to this listener.
//! Run the echo endpoint with `cargo run -p stratalith-websocket-server --example echo`.
//! Run the RFC 6455 wire tests with `cargo test -p stratalith-websocket-server --test network`.

#![deny(unsafe_code)]

mod input;
#[cfg(target_os = "linux")]
pub mod reactor;

use input::Input;
use std::io::{self, Write};
use std::net::{Shutdown, TcpListener, TcpStream};
use std::sync::{Arc, Mutex, Weak};
use std::thread::{self, JoinHandle};
use std::time::{Duration, Instant};
use stratalith_websocket::{
    Endpoint, Event, Open, ReceiveProgress, Server, ServerOpeningHandshake,
};
pub use stratalith_websocket::{Limits, Message};

const OPENING_HANDSHAKE_TIMEOUT: Duration = Duration::from_secs(10);
const WRITE_TIMEOUT: Duration = Duration::from_secs(10);
const CLOSING_HANDSHAKE_TIMEOUT: Duration = Duration::from_secs(5);

/// Accepts one TCP connection. Its worker performs the opening handshake and invokes
/// the application only after the upgrade. Call again immediately to accept another peer.
/// Dropping the join handle detaches the worker. Handshake, protocol and application
/// errors are returned by the worker, independently of the listener.
///
/// Returning `Ok(())` from the application starts the closing handshake if the peer
/// is still open (RFC 6455 §7.1.2). The opening handshake deadline is 10 seconds
/// and the closing handshake deadline is 5 seconds.
///
/// ```
/// use std::net::{TcpListener, TcpStream};
/// use stratalith_websocket_server::{accept, Limits};
/// let listener = TcpListener::bind(("127.0.0.1", 0))?;
/// let peer = TcpStream::connect(listener.local_addr()?)?;
///
/// let worker = accept(&listener, Limits::default(), |_| Ok(()))?;
/// drop(peer);
///
/// assert_eq!(worker.join().unwrap().unwrap_err().kind(), std::io::ErrorKind::UnexpectedEof);
/// # Ok::<(), std::io::Error>(())
/// ```
pub fn accept(
    listener: &TcpListener,
    limits: Limits,
    application: impl FnOnce(&mut Connection) -> io::Result<()> + Send + 'static,
) -> io::Result<JoinHandle<io::Result<()>>> {
    let (stream, _) = listener.accept()?;
    thread::Builder::new().spawn(move || {
        let mut connection = Connection::open(stream, limits)?;
        application(&mut connection)?;
        connection.finish()
    })
}

struct Peer {
    stream: TcpStream,
    // Serialize endpoint transitions and the bytes they emit in the same order.
    // The blocking socket read always occurs outside this lock.
    state: Mutex<State>,
}

enum State {
    Open(Endpoint<Server, Open>),
    WriteFailed(io::ErrorKind),
    Closed,
}

impl State {
    fn take_open(&mut self) -> io::Result<Option<Endpoint<Server, Open>>> {
        match std::mem::replace(self, Self::Closed) {
            Self::Open(endpoint) => Ok(Some(endpoint)),
            Self::WriteFailed(kind) => Err(kind.into()),
            Self::Closed => Ok(None),
        }
    }
}

/// Yields complete text and binary messages. A peer Close ends iteration after
/// its reply has been written. A lost transport or protocol failure yields one error.
pub struct Connection {
    peer: Arc<Peer>,
    input: Input,
}

impl Connection {
    fn open(stream: TcpStream, limits: Limits) -> io::Result<Self> {
        stream.set_write_timeout(Some(WRITE_TIMEOUT))?;
        let mut input = Input::default();
        let deadline = Instant::now() + OPENING_HANDSHAKE_TIMEOUT;
        let server_handshake = loop {
            input.read_more(&stream, Some(deadline))?;
            if let Some(server_handshake) = input.exchange(&stream, |bytes, reply| {
                ServerOpeningHandshake::read(bytes, limits, reply)
            })? {
                break server_handshake;
            }
        };
        let mut reply = Vec::new();
        let endpoint = server_handshake.accept(&[], &mut reply);
        (&stream).write_all(&reply)?;
        stream.set_read_timeout(None)?;
        Ok(Self {
            peer: Arc::new(Peer {
                stream,
                state: Mutex::new(State::Open(endpoint)),
            }),
            input,
        })
    }

    /// The handle can move to another thread and send while this worker waits for
    /// input. Keeping a handle after the worker exits does not retain the socket.
    ///
    /// ```
    /// # use std::{io::{self, Write}, net::{TcpListener, TcpStream}, sync::mpsc};
    /// # use stratalith_websocket_server::{accept, Limits, Message};
    /// # let listener = TcpListener::bind(("127.0.0.1", 0))?;
    /// # let mut client = TcpStream::connect(listener.local_addr()?)?;
    /// # client.write_all(b"GET / HTTP/1.1\r\nHost: localhost\r\nUpgrade: websocket\r\nConnection: Upgrade\r\nSec-WebSocket-Key: dGhlIHNhbXBsZSBub25jZQ==\r\nSec-WebSocket-Version: 13\r\n\r\n")?;
    /// let (tx, rx) = mpsc::channel();
    /// let worker = accept(&listener, Limits::default(), move |connection| {
    ///
    ///     let sender = connection.sender();
    ///
    ///     tx.send(sender).unwrap();
    ///     Ok(())
    /// })?;
    /// let sender = rx.recv().unwrap();
    /// drop(client);
    /// let _ = worker.join().unwrap();
    ///
    /// assert_eq!(sender.send(&Message::Binary(vec![])).unwrap_err().kind(), io::ErrorKind::NotConnected);
    /// # Ok::<(), io::Error>(())
    /// ```
    pub fn sender(&self) -> Sender {
        Sender(Arc::downgrade(&self.peer))
    }

    fn receive(&mut self) -> io::Result<Option<Message>> {
        let stream = &self.peer.stream;
        loop {
            {
                let mut state = self.peer.state.lock().unwrap();
                let Some(endpoint) = state.take_open()? else {
                    return Ok(None);
                };
                match self
                    .input
                    .exchange(stream, |bytes, reply| endpoint.receive(bytes, reply))?
                {
                    ReceiveProgress::Incomplete(endpoint) => *state = State::Open(endpoint),
                    ReceiveProgress::Event { endpoint, event } => {
                        *state = State::Open(endpoint);
                        if let Event::Message(message) = event {
                            return Ok(Some(message));
                        }
                        continue;
                    }
                    ReceiveProgress::ClosingHandshakeComplete(_) => {
                        let _ = stream.shutdown(Shutdown::Both);
                        return Ok(None);
                    }
                }
            }
            self.input.read_more(stream, None)?;
        }
    }

    // Take exclusive ownership of the closing endpoint before waiting for the peer.
    fn finish(&mut self) -> io::Result<()> {
        let Some(endpoint) = self.peer.state.lock().unwrap().take_open()? else {
            return Ok(());
        };
        let mut reply = Vec::new();
        let mut closing = endpoint
            .close(None, &mut reply)
            .map_err(|e| io::Error::other(e.error))?;
        let mut stream = &self.peer.stream;
        stream.write_all(&reply)?;
        let deadline = Instant::now() + CLOSING_HANDSHAKE_TIMEOUT;
        loop {
            match self
                .input
                .exchange(stream, |bytes, reply| closing.receive(bytes, reply))?
            {
                ReceiveProgress::ClosingHandshakeComplete(_) => return Ok(()),
                ReceiveProgress::Event { endpoint, .. } => closing = endpoint,
                ReceiveProgress::Incomplete(endpoint) => {
                    closing = endpoint;
                    self.input.read_more(stream, Some(deadline))?;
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
            let _ = self.peer.stream.shutdown(Shutdown::Both);
        }
        result.transpose()
    }
}

impl Drop for Connection {
    fn drop(&mut self) {
        let _ = self.peer.stream.shutdown(Shutdown::Both);
    }
}

/// A send-only handle for one peer. Clones share the same wire order.
#[derive(Clone)]
pub struct Sender(Weak<Peer>);

impl Sender {
    /// Writes a complete message. A failed write terminates this connection because
    /// part of the frame may already be on the wire. Socket writes time out after
    /// 10 seconds without progress.
    ///
    /// ```
    /// # use std::{io::{self, BufRead, BufReader, Read, Write}, net::{TcpListener, TcpStream}};
    /// # use stratalith_websocket_server::{accept, Limits, Message};
    /// # let listener = TcpListener::bind(("127.0.0.1", 0))?;
    /// # let mut client = TcpStream::connect(listener.local_addr()?)?;
    /// # client.write_all(b"GET / HTTP/1.1\r\nHost: localhost\r\nUpgrade: websocket\r\nConnection: Upgrade\r\nSec-WebSocket-Key: dGhlIHNhbXBsZSBub25jZQ==\r\nSec-WebSocket-Version: 13\r\n\r\n")?;
    /// let greeting = Message::Text("hi".into());
    ///
    /// let worker = accept(&listener, Limits::default(), move |connection| {
    ///     connection.sender().send(&greeting)
    /// })?;
    ///
    /// # let mut client = BufReader::new(client);
    /// # while client.read_line(&mut String::new())? > 2 {}
    /// let mut frame = [0; 4];
    /// client.read_exact(&mut frame)?;
    /// assert_eq!(&frame, b"\x81\x02hi");
    /// # drop(client);
    /// # let _ = worker.join().unwrap();
    /// # Ok::<(), io::Error>(())
    /// ```
    pub fn send(&self, message: &Message) -> io::Result<()> {
        let peer = self.0.upgrade().ok_or(io::ErrorKind::NotConnected)?;
        let mut state = peer.state.lock().unwrap();
        let State::Open(endpoint) = &mut *state else {
            return Err(io::ErrorKind::NotConnected.into());
        };
        let mut frame = Vec::new();
        endpoint.send_message(message, &mut frame);
        if let Err(error) = (&peer.stream).write_all(&frame) {
            *state = State::WriteFailed(error.kind());
            let _ = peer.stream.shutdown(Shutdown::Both);
            return Err(error);
        }
        Ok(())
    }
}
