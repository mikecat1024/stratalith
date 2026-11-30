//! Single-threaded Linux WebSocket server. The caller drives all connections
//! by polling for events. Return to the loop promptly after handling each event.
//!
//! ```
//! use std::{io::Write, net::{TcpListener, TcpStream}};
//! use stratalith_websocket_server::{Limits, Message, reactor::{Reactor, Event}};
//! let listener = TcpListener::bind(("127.0.0.1", 0))?;
//! # let mut client = TcpStream::connect(listener.local_addr()?)?;
//! # client.write_all(b"GET / HTTP/1.1\r\nHost: localhost\r\nUpgrade: websocket\r\nConnection: Upgrade\r\nSec-WebSocket-Key: dGhlIHNhbXBsZSBub25jZQ==\r\nSec-WebSocket-Version: 13\r\n\r\n")?;
//!
//! let mut server = Reactor::new(listener, Limits::default(), 2 * 1024 * 1024)?;
//! let Event::Opened(peer) = server.next_event()? else { panic!("expected upgrade") };
//! server.send(peer, &Message::Text("welcome".into()))?;
//! server.close(peer)?;
//! # client.write_all(b"\x88\x80\0\0\0\0")?;
//! let end = server.next_event()?;
//!
//! assert!(matches!(end, Event::Disconnected(id) if id == peer));
//! # Ok::<(), std::io::Error>(())
//! ```
mod epoll;
mod peer;

use crate::{Limits, Message};
use epoll::{Epoll, Interest};
use peer::Peer;
use std::{
    collections::{BTreeSet, HashMap, HashSet, VecDeque},
    io::{self, Read},
    net::{TcpListener, TcpStream},
    os::unix::net::UnixStream,
    time::Instant,
};

/// IDs are unique for the life of this reactor, including across fd reuse.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct PeerId(u64);

const LISTENER: PeerId = PeerId(0);
const NOTIFICATION: PeerId = PeerId(u64::MAX);
const BATCH: usize = 64;

pub enum Event {
    Opened(PeerId),
    Message(PeerId, Message),
    /// Delivered once for every accepted peer, including failed upgrades.
    Disconnected(PeerId),
}

pub enum Input {
    Accepted(TcpStream),
    Notified,
    Peer(Event),
}

pub struct Reactor {
    listener: Option<TcpListener>,
    notifications: Option<UnixStream>,
    poller: Epoll,
    limits: Limits,
    output_limit: usize,
    last_id: u64,
    peers: HashMap<PeerId, Peer>,
    deadlines: BTreeSet<(Instant, PeerId)>,
    ready: VecDeque<PeerId>,
    scheduled: HashSet<PeerId>,
    turns_left: usize,
    disconnected: VecDeque<PeerId>,
}

impl Reactor {
    /// The output limit counts unsent wire bytes per peer, including frame headers.
    pub fn new(listener: TcpListener, limits: Limits, output_limit: usize) -> io::Result<Self> {
        Self::open(Some(listener), None, limits, output_limit)
    }

    /// Write a byte to the other end of the stream after queuing work. One
    /// notification can cover several messages. Only the accepting worker needs a listener.
    ///
    /// ```
    /// use std::{io::Write, os::unix::net::UnixStream};
    /// use stratalith_websocket_server::{Limits, reactor::{Input, Reactor}};
    /// let (reader, mut writer) = UnixStream::pair()?;
    ///
    /// let mut worker = Reactor::worker(None, reader, Limits::default(), 1024)?;
    /// writer.write_all(&[1])?;
    /// let input = worker.next_input()?;
    ///
    /// assert!(matches!(input, Input::Notified));
    /// # Ok::<(), std::io::Error>(())
    /// ```
    pub fn worker(
        listener: Option<TcpListener>,
        notifications: UnixStream,
        limits: Limits,
        output_limit: usize,
    ) -> io::Result<Self> {
        Self::open(listener, Some(notifications), limits, output_limit)
    }

    fn open(
        listener: Option<TcpListener>,
        notifications: Option<UnixStream>,
        limits: Limits,
        output_limit: usize,
    ) -> io::Result<Self> {
        let poller = Epoll::open()?;
        let read = Interest {
            read: true,
            write: false,
        };
        if let Some(socket) = &listener {
            socket.set_nonblocking(true)?;
            poller.watch(socket, LISTENER.0, true, read)?;
        }
        if let Some(socket) = &notifications {
            socket.set_nonblocking(true)?;
            poller.watch(socket, NOTIFICATION.0, true, read)?;
        }
        Ok(Self {
            listener,
            notifications,
            poller,
            limits,
            output_limit,
            last_id: 0,
            peers: HashMap::new(),
            deadlines: BTreeSet::new(),
            ready: VecDeque::new(),
            scheduled: HashSet::new(),
            turns_left: 0,
            disconnected: VecDeque::new(),
        })
    }

    /// Waits for an application event, servicing socket readiness and deadlines.
    pub fn next_event(&mut self) -> io::Result<Event> {
        loop {
            match self.next_input()? {
                Input::Peer(event) => return Ok(event),
                Input::Accepted(socket) => self.attach(socket)?,
                Input::Notified => {}
            }
        }
    }

    /// Returns accepted sockets before their handshake so the caller can move
    /// them to their owning reactor. See [`Self::attach`].
    ///
    /// ```
    /// use std::net::{TcpListener, TcpStream};
    /// use stratalith_websocket_server::{Limits, reactor::{Reactor, Input}};
    /// let listener = TcpListener::bind(("127.0.0.1", 0))?;
    /// let _client = TcpStream::connect(listener.local_addr()?)?;
    /// let mut reactor = Reactor::new(listener, Limits::default(), 1024)?;
    ///
    /// let input = reactor.next_input()?;
    ///
    /// assert!(matches!(input, Input::Accepted(_)));
    /// # Ok::<(), std::io::Error>(())
    /// ```
    pub fn next_input(&mut self) -> io::Result<Input> {
        loop {
            if let Some(id) = self.disconnected.pop_front() {
                return Ok(Input::Peer(Event::Disconnected(id)));
            }
            if self.ready.is_empty() || self.turns_left == 0 {
                self.refill()?;
                self.turns_left = BATCH;
            }
            let Some(id) = self.ready.pop_front() else {
                continue;
            };
            self.scheduled.remove(&id);
            self.turns_left -= 1;
            if id == LISTENER {
                match self.listener.as_ref().unwrap().accept() {
                    Ok((socket, _)) => {
                        // Try the remaining backlog after other ready sockets.
                        self.schedule(LISTENER);
                        return Ok(Input::Accepted(socket));
                    }
                    Err(e)
                        if matches!(
                            e.kind(),
                            io::ErrorKind::WouldBlock
                                | io::ErrorKind::ConnectionAborted
                                | io::ErrorKind::ConnectionReset
                                | io::ErrorKind::Interrupted
                        ) =>
                    {
                        continue;
                    }
                    Err(e) => return Err(e),
                }
            }
            if id == NOTIFICATION {
                match self.notifications.as_mut().unwrap().read(&mut [0; 4096]) {
                    Ok(0) => return Err(io::ErrorKind::BrokenPipe.into()),
                    Ok(_) => return Ok(Input::Notified),
                    Err(e)
                        if matches!(
                            e.kind(),
                            io::ErrorKind::WouldBlock | io::ErrorKind::Interrupted
                        ) =>
                    {
                        continue;
                    }
                    Err(e) => return Err(e),
                }
            }
            let limits = self.limits;
            if let Ok(Some(event)) = self.update(id, |peer| peer.service(id, limits)) {
                return Ok(Input::Peer(event));
            }
        }
    }

    /// On overflow, returns `WouldBlock` and stops accepting messages for this
    /// peer. Already queued frames drain before disconnect, subject to the
    /// write deadline. Other recipients can continue accepting messages.
    pub fn send(&mut self, id: PeerId, message: &Message) -> io::Result<()> {
        self.update(id, |peer| peer.send(message))?
            .ok_or(io::ErrorKind::NotConnected.into())
    }

    /// Pauses or resumes input for an open peer, including already buffered frames.
    /// Outgoing frames continue to drain while the application handles its request.
    ///
    /// ```
    /// use std::{io::Write, net::{TcpListener, TcpStream}};
    /// use stratalith_websocket_server::{Limits, Message, reactor::{Event, Reactor}};
    /// let listener = TcpListener::bind(("127.0.0.1", 0))?;
    /// let mut client = TcpStream::connect(listener.local_addr()?)?;
    /// client.write_all(b"GET / HTTP/1.1\r\nHost: localhost\r\nUpgrade: websocket\r\nConnection: Upgrade\r\nSec-WebSocket-Key: dGhlIHNhbXBsZSBub25jZQ==\r\nSec-WebSocket-Version: 13\r\n\r\n\x82\x81\0\0\0\0x")?;
    /// let mut reactor = Reactor::new(listener, Limits::default(), 1024)?;
    /// let Event::Opened(peer) = reactor.next_event()? else { unreachable!() };
    ///
    /// reactor.set_read_paused(peer, true)?;
    /// reactor.set_read_paused(peer, false)?;
    /// let frame = reactor.next_event()?;
    ///
    /// assert!(matches!(frame, Event::Message(id, Message::Binary(bytes)) if id == peer && bytes == b"x"));
    /// # Ok::<(), std::io::Error>(())
    /// ```
    pub fn set_read_paused(&mut self, id: PeerId, paused: bool) -> io::Result<()> {
        self.update(id, |peer| {
            peer.set_read_paused(paused);
            Ok(())
        })
    }

    /// Starts a closing handshake. The reactor continues serving other peers
    /// while awaiting the reply or the five-second closing deadline.
    pub fn close(&mut self, id: PeerId) -> io::Result<()> {
        self.update(id, Peer::close)
    }

    fn schedule(&mut self, id: PeerId) {
        if self.scheduled.insert(id) {
            self.ready.push_back(id);
        }
    }

    fn refill(&mut self) -> io::Result<()> {
        let now = Instant::now();
        while let Some(&(deadline, id)) = self.deadlines.first() {
            if deadline > now {
                break;
            }
            self.remove(id);
        }
        let timeout = if !self.ready.is_empty() || !self.disconnected.is_empty() {
            0
        } else if let Some(&(deadline, _)) = self.deadlines.first() {
            let remaining = deadline.saturating_duration_since(now);
            remaining
                .as_millis()
                .saturating_add(1)
                .min(i32::MAX as u128) as i32
        } else {
            -1
        };
        let mut tokens = [0; BATCH];
        let count = self.poller.wait(&mut tokens, timeout)?;
        for &token in &tokens[..count] {
            self.schedule(PeerId(token));
        }
        Ok(())
    }

    /// Starts the opening handshake on this reactor. All subsequent events and
    /// output for this socket belong to this reactor.
    ///
    /// ```
    /// use std::net::{TcpListener, TcpStream};
    /// use stratalith_websocket_server::{Limits, reactor::{Reactor, Event}};
    /// let listener = TcpListener::bind(("127.0.0.1", 0))?;
    /// let client = TcpStream::connect(listener.local_addr()?)?;
    /// let (socket, _) = listener.accept()?;
    /// let mut reactor = Reactor::new(listener, Limits::default(), 1024)?;
    /// drop(client);
    ///
    /// reactor.attach(socket)?;
    /// let event = reactor.next_event()?;
    ///
    /// assert!(matches!(event, Event::Disconnected(_)));
    /// # Ok::<(), std::io::Error>(())
    /// ```
    pub fn attach(&mut self, socket: TcpStream) -> io::Result<()> {
        self.last_id = self
            .last_id
            .checked_add(1)
            .filter(|id| *id != NOTIFICATION.0)
            .ok_or_else(|| io::Error::other("peer IDs exhausted"))?;
        let id = PeerId(self.last_id);
        socket.set_nonblocking(true)?;
        let peer = Peer::new(socket, self.output_limit);
        self.poller
            .watch(&peer.socket, id.0, true, peer.interest())?;
        self.deadlines.insert((peer.deadline().unwrap(), id));
        self.peers.insert(id, peer);
        Ok(())
    }

    // Change readiness interest and the one timer entry together with peer state.
    fn update<T>(
        &mut self,
        id: PeerId,
        operation: impl FnOnce(&mut Peer) -> io::Result<T>,
    ) -> io::Result<T> {
        let peer = self.peers.get_mut(&id).ok_or(io::ErrorKind::NotConnected)?;
        let previous = peer.interest();
        let deadline = peer.deadline();
        let result = operation(peer);
        let interest = peer.interest();
        if deadline != peer.deadline() {
            if let Some(old) = deadline {
                self.deadlines.remove(&(old, id));
            }
            if let Some(new) = peer.deadline() {
                self.deadlines.insert((new, id));
            }
        }
        let failed = result
            .as_ref()
            .is_err_and(|e| e.kind() != io::ErrorKind::WouldBlock);
        if failed || peer.finished() {
            self.remove(id);
        } else {
            if previous != interest
                && let Err(error) = self.poller.watch(
                    &peer.socket,
                    id.0,
                    !previous.read && !previous.write,
                    interest,
                )
            {
                self.remove(id);
                return Err(error);
            }
            if peer.buffered_input_ready() {
                self.schedule(id);
            }
        }
        result
    }

    fn remove(&mut self, id: PeerId) {
        if let Some(peer) = self.peers.remove(&id) {
            if let Some(deadline) = peer.deadline() {
                self.deadlines.remove(&(deadline, id));
            }
            self.disconnected.push_back(id);
        }
    }
}
