//! Each worker owns a reactor, a target shard and its store connection. Only
//! worker zero accepts sockets. A peer ID is local to its reactor for life.
use super::connection::{decode, encode};
use deltalith_protocol::{Message, Relay, TargetId, batch};
use deltalith_store::DeltaStore;
use std::{
    collections::{HashMap, VecDeque},
    hash::{DefaultHasher, Hash, Hasher},
    io::{self, Write},
    net::{TcpListener, TcpStream},
    os::unix::net::UnixStream,
    sync::{
        Arc,
        atomic::{AtomicBool, Ordering},
        mpsc::{self, Receiver, SyncSender},
    },
    thread,
};
use websocket_server::{
    Limits, Message as Frame,
    reactor::{Event, Input, PeerId, Reactor},
};

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
struct Peer {
    worker: usize,
    id: PeerId,
}

enum Request {
    Route(Peer, deltalith_protocol::batch::Frame),
    Disconnect(Peer),
}

// Each credit covers either a message or its acknowledgement. Stop has one
// reserved slot per source and can interrupt either kind of wait.
const TRANSFER_WINDOW: usize = 8;
const REQUEST_WINDOW: usize = 16;

enum Packet {
    Request(Forwarded),
    Complete(Completion),
    Transfer { from: usize, action: Transfer },
    Received,
    Stop,
}

struct Forwarded {
    from: usize,
    work: Request,
}

enum Transfer {
    Attach(TcpStream),
    Deliver(PeerId, Arc<Frame>),
}

enum Completion {
    Resume(PeerId),
    Reject(PeerId, String),
    Disconnected,
}

enum Exit {
    Stopped,
    Failed(io::Error),
}

impl From<io::Error> for Exit {
    fn from(error: io::Error) -> Self {
        Self::Failed(error)
    }
}

type Running<T> = Result<T, Exit>;

struct Mailbox {
    queue: SyncSender<Packet>,
    wake: UnixStream,
    notified: AtomicBool,
}

impl Mailbox {
    fn post(&self, packet: Packet) -> Running<()> {
        self.queue.try_send(packet).map_err(|error| match error {
            mpsc::TrySendError::Full(_) => {
                Exit::Failed(io::Error::other("worker exceeded its mailbox credits"))
            }
            mpsc::TrySendError::Disconnected(_) => Exit::Stopped,
        })?;
        self.notify()
    }

    fn notify(&self) -> Running<()> {
        if self.notified.swap(true, Ordering::AcqRel) {
            return Ok(());
        }
        loop {
            match (&self.wake).write(&[1]) {
                Ok(1) => return Ok(()),
                Ok(_) => return Err(io::Error::from(io::ErrorKind::WriteZero).into()),
                // Unread notifications already make the reactor runnable.
                Err(e) if e.kind() == io::ErrorKind::WouldBlock => return Ok(()),
                Err(e) if e.kind() == io::ErrorKind::Interrupted => continue,
                Err(e)
                    if matches!(
                        e.kind(),
                        io::ErrorKind::BrokenPipe | io::ErrorKind::ConnectionReset
                    ) =>
                {
                    return Err(Exit::Stopped);
                }
                Err(e) => return Err(e.into()),
            }
        }
    }
}

struct Worker<S> {
    index: usize,
    server: Reactor,
    relay: Relay<Peer, Peer, S>,
    inbox: Receiver<Packet>,
    // Deferred work still occupies one of the originating worker's request slots.
    deferred: VecDeque<Forwarded>,
    mailboxes: Arc<[Mailbox]>,
    pending_transfers: usize,
    pending_requests: usize,
    next_owner: usize,
    // Only shards contacted by this connection need a disconnect request.
    subscriptions: HashMap<PeerId, Vec<usize>>,
}

pub(super) struct Pool<S>(Vec<Worker<S>>);

impl<S: DeltaStore + Send> Pool<S> {
    pub(super) fn new(listener: TcpListener, stores: Vec<S>) -> io::Result<Self> {
        let count = stores.len();
        let capacity = count
            .checked_mul(TRANSFER_WINDOW + REQUEST_WINDOW + 1)
            .filter(|n| *n > 0)
            .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidInput, "invalid worker count"))?;
        let limits = Limits::default();
        let mut listener = Some(listener);
        let mut mailboxes = Vec::new();
        let mut reactors = Vec::new();
        for store in stores {
            let (read, wake) = UnixStream::pair()?;
            wake.set_nonblocking(true)?;
            let server =
                Reactor::worker(listener.take(), read, limits, limits.max_message_size + 10)?;
            let (queue, inbox) = mpsc::sync_channel(capacity);
            mailboxes.push(Mailbox {
                queue,
                wake,
                notified: AtomicBool::new(false),
            });
            reactors.push((store, server, inbox));
        }
        let mailboxes: Arc<[Mailbox]> = mailboxes.into();
        Ok(Self(
            reactors
                .into_iter()
                .enumerate()
                .map(|(index, (store, server, inbox))| Worker {
                    index,
                    server,
                    relay: Relay::with_store(store),
                    inbox,
                    mailboxes: mailboxes.clone(),
                    deferred: VecDeque::new(),
                    pending_transfers: 0,
                    pending_requests: 0,
                    next_owner: 0,
                    subscriptions: HashMap::new(),
                })
                .collect(),
        ))
    }

    #[cfg(test)]
    pub(super) fn shutdown(&self) -> impl FnOnce() + use<S> {
        let mailboxes = self.0[0].mailboxes.clone();
        move || {
            let _ = mailboxes[0].post(Packet::Stop);
        }
    }

    pub(super) fn run(self) -> io::Result<()> {
        let mut workers = self.0.into_iter();
        let first = workers.next().unwrap();
        thread::scope(|scope| {
            let mut threads = Vec::new();
            for worker in workers {
                threads.push(
                    thread::Builder::new()
                        .name(format!("relay-{}", worker.index))
                        .spawn_scoped(scope, move || worker.run())?,
                );
            }
            let mut result = first.run();
            for handle in threads {
                let worker_result = handle
                    .join()
                    .map_err(|_| io::Error::other("relay worker panicked"))?;
                result = result.and(worker_result);
            }
            result
        })
    }
}

impl<S> Drop for Worker<S> {
    fn drop(&mut self) {
        // A failed or panicking worker must also release workers waiting for
        // a reply from it, including on partial startup.
        for (index, mailbox) in self.mailboxes.iter().enumerate() {
            if index != self.index {
                let _ = mailbox.post(Packet::Stop);
            }
        }
    }
}

fn shard(target: TargetId, count: usize) -> usize {
    let mut hash = DefaultHasher::new();
    target.hash(&mut hash);
    (hash.finish() % count as u64) as usize
}

impl<S: DeltaStore> Worker<S> {
    fn run(mut self) -> io::Result<()> {
        match self.serve() {
            Ok(()) | Err(Exit::Stopped) => Ok(()),
            Err(Exit::Failed(error)) => Err(error),
        }
    }

    fn serve(&mut self) -> Running<()> {
        loop {
            match self.server.next_input()? {
                Input::Accepted(socket) => {
                    let owner = self.next_owner;
                    self.next_owner = (owner + 1) % self.mailboxes.len();
                    self.transfer(owner, Transfer::Attach(socket))?;
                }
                Input::Peer(event) => self.peer_event(event)?,
                Input::Notified => {
                    // Clear before draining. A concurrent next post either
                    // appears in this drain or leaves a fresh wake byte.
                    self.mailboxes[self.index]
                        .notified
                        .swap(false, Ordering::AcqRel);
                    // Bound the turn even if peers continuously refill the inbox.
                    let mut processed = 0;
                    while processed < 64 {
                        let Some(packet) = self
                            .deferred
                            .pop_front()
                            .map(Packet::Request)
                            .or_else(|| self.inbox.try_recv().ok())
                        else {
                            break;
                        };
                        self.dispatch(packet)?;
                        processed += 1;
                    }
                    // One read can coalesce many notifications. Re-arm if a
                    // message remains after the turn's budget.
                    if processed == 64 {
                        self.mailboxes[self.index].notify()?;
                    }
                }
            }
        }
    }

    fn peer_event(&mut self, event: Event) -> Running<()> {
        match event {
            Event::Opened(_) => {}
            Event::Disconnected(id) => {
                let peer = Peer {
                    worker: self.index,
                    id,
                };
                for owner in self.subscriptions.remove(&id).unwrap_or_default() {
                    self.request(owner, Request::Disconnect(peer))?;
                }
            }
            Event::Message(id, frame) => {
                let message = match decode(frame) {
                    Ok(message) => message,
                    Err(error) => {
                        self.reject(id, error);
                        return Ok(());
                    }
                };
                let target = match &message {
                    batch::Frame::Replay(state)
                    | batch::Frame::Single(Message::Subscribe(state)) => state.target,
                    batch::Frame::Single(Message::Delta(delta)) => delta.target,
                    batch::Frame::Deltas(rows) => rows[0].target,
                    batch::Frame::Single(Message::Subscribed(_) | Message::Persisted { .. }) => {
                        self.reject(id, "unexpected relay response from client");
                        return Ok(());
                    }
                };
                let owner = shard(target, self.mailboxes.len());
                if matches!(
                    message,
                    batch::Frame::Replay(_) | batch::Frame::Single(Message::Subscribe(_))
                ) {
                    let owners = self.subscriptions.entry(id).or_default();
                    if !owners.contains(&owner) {
                        owners.push(owner);
                    }
                }
                let peer = Peer {
                    worker: self.index,
                    id,
                };
                self.request(owner, Request::Route(peer, message))?;
            }
        }
        Ok(())
    }

    fn reject(&mut self, peer: PeerId, error: impl std::fmt::Display) {
        eprintln!("Peer {}/{peer:?}: {error}", self.index);
        let _ = self.server.close(peer);
    }

    fn request(&mut self, owner: usize, work: Request) -> Running<()> {
        if owner == self.index {
            if let Completion::Reject(peer, reason) = self.apply(work)? {
                self.reject(peer, reason);
            }
            return Ok(());
        }
        while self.pending_requests == REQUEST_WINDOW {
            let packet = match self.deferred.pop_front() {
                Some(request) => Packet::Request(request),
                None => self.receive()?,
            };
            self.dispatch(packet)?;
        }
        if let Request::Route(peer, _) = &work {
            // The next frame, including Close, must follow this request.
            // A peer removed by the reactor still gets its disconnect event.
            let _ = self.server.set_read_paused(peer.id, true);
        }
        self.mailboxes[owner].post(Packet::Request(Forwarded {
            from: self.index,
            work,
        }))?;
        self.pending_requests += 1;
        Ok(())
    }

    fn receive(&self) -> Running<Packet> {
        self.inbox.recv().map_err(|_| Exit::Stopped)
    }

    fn dispatch(&mut self, packet: Packet) -> Running<()> {
        if let Some(request) = self.progress(packet)? {
            let result = self.apply(request.work)?;
            self.mailboxes[request.from].post(Packet::Complete(result))?;
        }
        Ok(())
    }

    fn apply(&mut self, work: Request) -> Running<Completion> {
        match work {
            Request::Disconnect(peer) => {
                self.relay.disconnect(&peer);
                Ok(Completion::Disconnected)
            }
            Request::Route(peer, input) => {
                let replay = matches!(input, batch::Frame::Replay(_));
                let mut route = deltalith_protocol::Route::from(input);
                loop {
                    let deliveries = match self.relay.route_page(peer, &peer, &mut route) {
                        Ok(Some(deliveries)) => deliveries,
                        Ok(None) => break,
                        Err(error) => return Ok(Completion::Reject(peer.id, error.to_string())),
                    };
                    for delivery in encode(deliveries, replay) {
                        let frame = Arc::new(Frame::Binary(delivery.bytes));
                        for to in delivery.recipients {
                            self.transfer(to.worker, Transfer::Deliver(to.id, frame.clone()))?;
                        }
                    }
                }
                Ok(Completion::Resume(peer.id))
            }
        }
    }

    fn transfer(&mut self, owner: usize, action: Transfer) -> Running<()> {
        if owner == self.index {
            return self.socket_action(action);
        }
        while self.pending_transfers == TRANSFER_WINDOW {
            // Service incoming output even when two shards fill each other's
            // windows. Only new relay requests wait for this route to finish.
            let packet = self.receive()?;
            if let Some(request) = self.progress(packet)? {
                self.deferred.push_back(request);
            }
        }
        self.mailboxes[owner].post(Packet::Transfer {
            from: self.index,
            action,
        })?;
        self.pending_transfers += 1;
        Ok(())
    }

    fn socket_action(&mut self, action: Transfer) -> Running<()> {
        match action {
            Transfer::Attach(socket) => self.server.attach(socket)?,
            Transfer::Deliver(peer, frame) => {
                // Reactor evicts an overflowing peer, which can resume by replay.
                let _ = self.server.send(peer, &frame);
            }
        }
        Ok(())
    }

    fn progress(&mut self, packet: Packet) -> Running<Option<Forwarded>> {
        match packet {
            Packet::Request(request) => return Ok(Some(request)),
            Packet::Complete(result) => {
                self.pending_requests -= 1;
                match result {
                    Completion::Resume(peer) => {
                        let _ = self.server.set_read_paused(peer, false);
                    }
                    Completion::Reject(peer, reason) => self.reject(peer, reason),
                    Completion::Disconnected => {}
                }
            }
            Packet::Transfer { from, action } => {
                self.socket_action(action)?;
                self.mailboxes[from].post(Packet::Received)?;
            }
            Packet::Received => self.pending_transfers -= 1,
            Packet::Stop => return Err(Exit::Stopped),
        }
        Ok(None)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use deltalith_protocol::{Apply, Session};
    use deltalith_store::{Delta, MemoryStore, PutOutcome, StoredHistory};
    use std::time::Duration;
    use websocket_client::{Connection, OpeningHandshakeRequest, connect};

    fn send(socket: &Connection, message: Message) {
        socket
            .sender()
            .send(&Frame::Binary(message.to_bytes()))
            .unwrap();
    }

    fn read(socket: &mut Connection) -> Message {
        let batch::Frame::Single(message) = decode(socket.next().unwrap().unwrap()).unwrap() else {
            panic!("expected a single reply")
        };
        message
    }

    fn target_on_worker(owner: usize) -> TargetId {
        (0u128..256)
            .map(|id| TargetId(id.to_be_bytes()))
            .find(|target| shard(*target, 2) == owner)
            .unwrap()
    }

    fn open(address: &str) -> Connection {
        let request = OpeningHandshakeRequest::new(address, "/").unwrap();
        connect(address, request, Limits::default()).unwrap()
    }

    struct PausedRead {
        started: SyncSender<thread::ThreadId>,
        resume: Receiver<()>,
    }

    impl DeltaStore for PausedRead {
        type Error = io::Error;
        const DURABLE: bool = false;

        async fn load(&mut self, _: TargetId) -> io::Result<StoredHistory> {
            self.started.send(thread::current().id()).unwrap();
            self.resume
                .recv_timeout(Duration::from_secs(10))
                .map_err(io::Error::other)?;
            Ok(StoredHistory::new())
        }

        async fn put(&mut self, _: &Delta) -> io::Result<PutOutcome> {
            unreachable!("this test only subscribes")
        }
    }

    #[test]
    fn connections_on_the_same_worker_can_load_independent_histories_concurrently() {
        let listener = TcpListener::bind(("127.0.0.1", 0)).unwrap();
        let address = listener.local_addr().unwrap().to_string();
        let (started, reads) = mpsc::sync_channel(2);
        let mut stores = Vec::new();
        let resume = [0, 1].map(|_| {
            let (release, resume) = mpsc::channel();
            stores.push(PausedRead {
                started: started.clone(),
                resume,
            });
            release
        });
        let pool = Pool::new(listener, stores).unwrap();
        let stop = pool.shutdown();
        let server = thread::spawn(move || pool.run());
        let [first_peer, _middle_peer, third_peer] = [0, 1, 2].map(|_| open(&address));

        // Both peers belong to worker zero. Hold its first request on worker one
        // while the same reactor starts a second read on its own shard.
        let [first, second] = [(&first_peer, 1), (&third_peer, 0)].map(|(socket, owner)| {
            let session = Session::new(target_on_worker(owner), [1; 16], (), |_, _| {
                Ok::<_, ()>(Apply::Applied)
            });

            send(socket, session.subscribe());
            reads.recv_timeout(Duration::from_secs(3))
        });
        for release in resume {
            release.send(()).unwrap();
        }
        stop();
        server.join().unwrap().unwrap();

        assert_ne!(first.unwrap(), second.unwrap());
    }

    #[test]
    fn opposite_shards_replay_in_order_across_multiple_delivery_windows() {
        let listener = TcpListener::bind(("127.0.0.1", 0)).unwrap();
        let address = listener.local_addr().unwrap().to_string();
        let pool = Pool::new(
            listener,
            vec![MemoryStore::default(), MemoryStore::default()],
        )
        .unwrap();
        let stop = pool.shutdown();
        let server = thread::spawn(move || pool.run());
        // Accept order makes socket 0 local to worker 0 and socket 1 local to worker 1.
        let sockets = [1, 0].map(|owner| (open(&address), target_on_worker(owner)));
        let (completed, results) = mpsc::channel();

        for (mut socket, target) in sockets {
            let completed = completed.clone();
            thread::spawn(move || {
                let mut session =
                    Session::new(target, [1; 16], (), |_, _| Ok::<_, ()>(Apply::Applied));
                let empty = session.subscribe();
                send(&socket, session.subscribe());
                assert!(matches!(read(&mut socket), Message::Subscribed(_)));
                let deltas = session
                    .publish((0..4 * TRANSFER_WINDOW).map(|n| n.to_le_bytes().to_vec()))
                    .outgoing;
                for delta in &deltas {
                    send(&socket, Message::Delta(delta.clone()));
                }

                send(&socket, empty);
                let replay: Vec<_> = deltas.iter().map(|_| read(&mut socket)).collect();
                let end = read(&mut socket);

                assert_eq!(
                    replay,
                    deltas.into_iter().map(Message::Delta).collect::<Vec<_>>()
                );
                assert!(matches!(end, Message::Subscribed(request) if request.target == target));
                socket.close().unwrap();
                completed.send(()).unwrap();
            });
        }
        drop(completed);
        let finished: Vec<_> = (0..2)
            .map(|_| results.recv_timeout(Duration::from_secs(5)))
            .collect();
        stop();
        server.join().unwrap().unwrap();

        assert_eq!(finished, [Ok(()), Ok(())]);
    }
}
