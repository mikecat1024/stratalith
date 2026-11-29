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
    io,
    net::TcpListener,
    time::Instant,
};

/// IDs are unique for the life of this reactor, including across fd reuse.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct PeerId(u64);

const LISTENER: PeerId = PeerId(0);
const BATCH: usize = 64;

pub enum Event {
    Opened(PeerId),
    Message(PeerId, Message),
    /// Delivered once for every accepted peer, including failed upgrades.
    Disconnected(PeerId),
}

pub struct Reactor {
    listener: TcpListener,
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
        listener.set_nonblocking(true)?;
        let poller = Epoll::open()?;
        poller.watch(
            &listener,
            LISTENER.0,
            true,
            Interest {
                read: true,
                write: false,
            },
        )?;
        Ok(Self {
            listener,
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
            if let Some(id) = self.disconnected.pop_front() {
                return Ok(Event::Disconnected(id));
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
                self.accept()?;
                continue;
            }
            let limits = self.limits;
            if let Ok(Some(event)) = self.update(id, |peer| peer.service(id, limits)) {
                return Ok(event);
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

    fn accept(&mut self) -> io::Result<()> {
        for _ in 0..32 {
            let (socket, _) = match self.listener.accept() {
                Ok(pair) => pair,
                Err(e) if e.kind() == io::ErrorKind::WouldBlock => break,
                Err(e)
                    if matches!(
                        e.kind(),
                        io::ErrorKind::ConnectionAborted
                            | io::ErrorKind::ConnectionReset
                            | io::ErrorKind::Interrupted
                    ) =>
                {
                    continue;
                }
                Err(e) => return Err(e),
            };
            self.last_id = self
                .last_id
                .checked_add(1)
                .ok_or_else(|| io::Error::other("peer IDs exhausted"))?;
            let id = PeerId(self.last_id);
            socket.set_nonblocking(true)?;
            let peer = Peer::new(socket, self.output_limit);
            self.poller
                .watch(&peer.socket, id.0, true, peer.interest())?;
            self.deadlines.insert((peer.deadline().unwrap(), id));
            self.peers.insert(id, peer);
        }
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
        if failed || (!interest.read && !interest.write) {
            self.remove(id);
        } else {
            if previous != interest
                && let Err(error) = self.poller.watch(&peer.socket, id.0, false, interest)
            {
                self.remove(id);
                return Err(error);
            }
            if peer.buffered {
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
