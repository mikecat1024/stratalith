//! Incremental WebSocket transport. Each turn reads one chunk, decodes at most
//! one application event, and drains at most WRITE_QUANTUM queued bytes.
use super::{Event, PeerId, epoll::Interest};
use crate::{CLOSING_HANDSHAKE_TIMEOUT, Limits, Message, OPENING_HANDSHAKE_TIMEOUT, WRITE_TIMEOUT};
use std::{
    collections::VecDeque,
    io::{self, Read, Write},
    net::TcpStream,
    time::Instant,
};
use stratalith_websocket::{
    Closing, Endpoint, Event as WireEvent, Open, ReceiveProgress, Server, ServerOpeningHandshake,
};

const WRITE_QUANTUM: usize = 64 * 1024;

enum Phase {
    Opening {
        deadline: Instant,
    },
    Open(Endpoint<Server, Open>),
    Closing {
        endpoint: Endpoint<Server, Closing>,
        deadline: Instant,
    },
    Draining,
}

pub(super) struct Peer {
    pub socket: TcpStream,
    phase: Phase,
    input: Vec<u8>,
    cursor: usize,
    buffered: bool,
    read_paused: bool,
    output: VecDeque<u8>,
    output_limit: usize,
    write_deadline: Option<Instant>,
}

impl Peer {
    pub fn new(socket: TcpStream, output_limit: usize) -> Self {
        Self {
            socket,
            phase: Phase::Opening {
                deadline: Instant::now() + OPENING_HANDSHAKE_TIMEOUT,
            },
            input: Vec::new(),
            cursor: 0,
            buffered: false,
            read_paused: false,
            output: VecDeque::new(),
            output_limit,
            write_deadline: None,
        }
    }

    pub fn interest(&self) -> Interest {
        Interest {
            read: !self.read_paused && !matches!(self.phase, Phase::Draining),
            write: !self.output.is_empty(),
        }
    }

    pub fn set_read_paused(&mut self, paused: bool) {
        if matches!(self.phase, Phase::Open(_)) {
            self.read_paused = paused;
        }
    }

    pub fn buffered_input_ready(&self) -> bool {
        self.buffered && !self.read_paused
    }

    pub fn finished(&self) -> bool {
        matches!(self.phase, Phase::Draining) && self.output.is_empty()
    }

    pub fn deadline(&self) -> Option<Instant> {
        let handshake = match self.phase {
            Phase::Opening { deadline } | Phase::Closing { deadline, .. } => Some(deadline),
            _ => None,
        };
        handshake.into_iter().chain(self.write_deadline).min()
    }

    fn write_chunk(&self, bytes: &[u8]) -> io::Result<usize> {
        match (&self.socket).write(&bytes[..bytes.len().min(WRITE_QUANTUM)]) {
            Ok(0) => Err(io::ErrorKind::WriteZero.into()),
            Err(e) if retry_later(&e) => Ok(0),
            result => result,
        }
    }

    fn enqueue(&mut self, bytes: Vec<u8>) -> io::Result<()> {
        if bytes.is_empty() {
            return Ok(());
        }
        if bytes.len() > self.output_limit - self.output.len() {
            return Err(self.overflow());
        }
        if self.output.is_empty() {
            // Replays can enqueue many successive frames in one application turn.
            // Give a writable socket a chance to take each one immediately.
            let written = self.write_chunk(&bytes)?;
            if written < bytes.len() {
                self.output = bytes.into();
                self.output.drain(..written);
                self.write_deadline = Some(Instant::now() + WRITE_TIMEOUT);
            }
        } else {
            self.output.extend(bytes);
        }
        Ok(())
    }

    fn overflow(&mut self) -> io::Error {
        // A subscriber must be able to consume the already accepted prefix of
        // a replay, even when the complete history exceeds its output limit.
        self.phase = Phase::Draining;
        self.buffered = false;
        io::Error::new(io::ErrorKind::WouldBlock, "WebSocket output queue full")
    }

    pub fn send(&mut self, message: &Message) -> io::Result<Option<()>> {
        let Phase::Open(endpoint) = &mut self.phase else {
            return Ok(None);
        };
        let payload_size = match message {
            Message::Text(text) => text.len(),
            Message::Binary(bytes) => bytes.len(),
        };
        // Check before allocating the wire frame. enqueue accounts for its header too.
        if payload_size > self.output_limit - self.output.len() {
            return Err(self.overflow());
        }
        let mut frame = Vec::new();
        endpoint.send_message(message, &mut frame);
        self.enqueue(frame)?;
        Ok(Some(()))
    }

    pub fn close(&mut self) -> io::Result<()> {
        let phase = std::mem::replace(&mut self.phase, Phase::Draining);
        let Phase::Open(endpoint) = phase else {
            self.phase = phase;
            return Ok(());
        };
        let mut reply = Vec::new();
        self.read_paused = false;
        self.phase = Phase::Closing {
            endpoint: endpoint
                .close(None, &mut reply)
                .expect("empty Close is valid"),
            deadline: Instant::now() + CLOSING_HANDSHAKE_TIMEOUT,
        };
        self.enqueue(reply)
    }

    pub fn service(&mut self, id: PeerId, limits: Limits) -> io::Result<Option<Event>> {
        if !self.output.is_empty() {
            let written = self.write_chunk(self.output.as_slices().0)?;
            if written > 0 {
                self.output.drain(..written);
                self.write_deadline =
                    (!self.output.is_empty()).then(|| Instant::now() + WRITE_TIMEOUT);
            }
        }
        if self.read_paused || matches!(self.phase, Phase::Draining) {
            return Ok(None);
        }
        if !self.buffered {
            let mut chunk = [0; 8192];
            match self.socket.read(&mut chunk) {
                Ok(0) => return Err(io::ErrorKind::UnexpectedEof.into()),
                Ok(n) => {
                    self.input.drain(..self.cursor);
                    self.cursor = 0;
                    self.input.extend_from_slice(&chunk[..n]);
                }
                Err(e) if retry_later(&e) => return Ok(None),
                Err(e) => return Err(e),
            }
        }
        self.decode(id, limits)
    }

    fn decode(&mut self, id: PeerId, limits: Limits) -> io::Result<Option<Event>> {
        let mut bytes = &self.input[self.cursor..];
        let mut reply = Vec::new();
        let mut event = None;
        let phase = std::mem::replace(&mut self.phase, Phase::Draining);
        self.buffered = true;
        self.phase = match phase {
            Phase::Opening { deadline } => {
                match ServerOpeningHandshake::read(&mut bytes, limits, &mut reply) {
                    Ok(Some(opening)) => {
                        event = Some(Event::Opened(id));
                        Phase::Open(opening.accept(&[], &mut reply))
                    }
                    Ok(None) => {
                        self.buffered = false;
                        Phase::Opening { deadline }
                    }
                    Err(_) => Phase::Draining,
                }
            }
            Phase::Open(endpoint) => match endpoint.receive(&mut bytes, &mut reply) {
                Ok(ReceiveProgress::Event {
                    endpoint,
                    event: incoming,
                }) => {
                    if let WireEvent::Message(message) = incoming {
                        event = Some(Event::Message(id, message));
                    }
                    Phase::Open(endpoint)
                }
                Ok(ReceiveProgress::Incomplete(endpoint)) => {
                    self.buffered = false;
                    Phase::Open(endpoint)
                }
                Ok(ReceiveProgress::ClosingHandshakeComplete(_)) | Err(_) => Phase::Draining,
            },
            Phase::Closing { endpoint, deadline } => match endpoint.receive(&mut bytes, &mut reply)
            {
                Ok(ReceiveProgress::Event { endpoint, .. }) => {
                    Phase::Closing { endpoint, deadline }
                }
                Ok(ReceiveProgress::Incomplete(endpoint)) => {
                    self.buffered = false;
                    Phase::Closing { endpoint, deadline }
                }
                Ok(ReceiveProgress::ClosingHandshakeComplete(_)) | Err(_) => Phase::Draining,
            },
            Phase::Draining => unreachable!(),
        };
        self.cursor = self.input.len() - bytes.len();
        self.buffered &= !bytes.is_empty() && !matches!(self.phase, Phase::Draining);
        self.enqueue(reply)?;
        Ok(event)
    }
}

fn retry_later(error: &io::Error) -> bool {
    matches!(
        error.kind(),
        io::ErrorKind::WouldBlock | io::ErrorKind::Interrupted
    )
}
