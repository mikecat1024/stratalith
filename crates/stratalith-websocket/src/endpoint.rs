use alloc::{string::String, vec::Vec};
use core::{fmt, marker::PhantomData, num::NonZeroUsize};

use crate::frame::{self, ControlOpcode, Opcode};
use crate::message::{Event, Fragments, Incoming};
use crate::{CloseStatus, Limits, Message, ProtocolError};

/// Client role, with one masking-key source for the connection (RFC 6455 §5.3).
pub struct Client<M>(pub(super) M);
pub struct Server;

// Completing the opening handshake establishes the endpoint's role.
pub trait Role {
    const IS_CLIENT: bool;
    fn masking_key(&mut self) -> Option<[u8; 4]>;
}

impl<M: FnMut() -> [u8; 4]> Role for Client<M> {
    const IS_CLIENT: bool = true;
    fn masking_key(&mut self) -> Option<[u8; 4]> {
        Some((self.0)())
    }
}

impl Role for Server {
    const IS_CLIENT: bool = false;
    fn masking_key(&mut self) -> Option<[u8; 4]> {
        None
    }
}

/// The opening handshake is complete and the endpoint can send messages
/// (RFC 6455 §§4.1, 4.2.2, 6.1).
pub struct Open;
/// Local Close sent. A peer Close is still outstanding (RFC 6455 §7.1.3).
///
/// ```compile_fail,E0599
/// use stratalith_websocket::{Closing, Endpoint, Message, Server};
/// fn data_after_close(mut endpoint: Endpoint<Server, Closing>, out: &mut Vec<u8>) {
///     endpoint.send_message(&Message::Text("too late".into()), out);
/// }
/// ```
pub struct Closing;

pub trait ReceivingState {
    const CLOSE_SENT: bool;
}
impl ReceivingState for Open {
    const CLOSE_SENT: bool = false;
}
impl ReceivingState for Closing {
    const CLOSE_SENT: bool = true;
}

/// An established client or server. Receiving consumes ownership because a
/// peer Close or protocol error can end the ability to send messages.
pub struct Endpoint<R, S> {
    role: R,
    subprotocol: Option<String>,
    max_message_size: usize,
    fragments: Fragments,
    state: PhantomData<S>,
}

/// Each receive call can request more input, deliver an event, or complete
/// the closing handshake (RFC 6455 §§5.4–5.5, 7.1.2).
#[must_use]
pub enum ReceiveProgress<E> {
    /// Complete fragments have been consumed. Retain any partial frame in input.
    Incomplete(E),
    Event {
        endpoint: E,
        event: Event,
    },
    ClosingHandshakeComplete(ClosingHandshakeComplete),
}

/// The peer's Close frame has arrived and the local Close frame has been written
/// to the output buffer. Flush pending output before closing the transport.
/// Normally the server closes first and the client waits (RFC 6455 §§7.1.1–7.1.2).
pub struct ClosingHandshakeComplete {
    peer_status: Option<CloseStatus>,
}

impl ClosingHandshakeComplete {
    /// Records transport closure after the closing handshake (§§7.1.4–7.1.6).
    ///
    /// ```
    /// # use stratalith_websocket::*;
    /// # let mut request = Vec::new();
    /// # let fields = OpeningHandshakeRequest::new("localhost", "/").unwrap();
    /// # ClientOpeningHandshake::start(fields, [0; 16], || [0; 4], Limits::default(), &mut request);
    /// # let server_handshake = ServerOpeningHandshake::read(&mut request.as_slice(), Limits::default(), &mut Vec::new()).unwrap().unwrap();
    /// # let mut server = server_handshake.accept(&[], &mut Vec::new());
    /// let mut close = b"\x88\x80\0\0\0\0".as_slice();
    /// let ReceiveProgress::ClosingHandshakeComplete(complete) = server.receive(&mut close, &mut Vec::new()).unwrap()
    ///     else { panic!("expected Close") };
    ///
    /// let closed = complete.transport_closed();
    ///
    /// assert_eq!(closed, Closed::Clean(None));
    /// ```
    pub fn transport_closed(self) -> Closed {
        Closed::Clean(self.peer_status)
    }
}

/// Connection state after the adapter reports transport closure (RFC 6455 §7.1.4).
#[derive(Debug, PartialEq, Eq)]
pub enum Closed {
    Clean(Option<CloseStatus>),
    Abnormal,
}

impl Closed {
    /// RFC 6455 §7.1.5. Status 1005 denotes an empty peer Close and 1006
    /// denotes loss of transport before receiving a Close.
    ///
    /// ```
    /// use stratalith_websocket::Closed;
    /// let closure = Closed::Abnormal;
    ///
    /// let code = closure.code();
    ///
    /// assert_eq!(code, 1006);
    /// ```
    pub fn code(&self) -> u16 {
        match self {
            Self::Clean(Some(status)) => status.code(),
            Self::Clean(None) => 1005,
            Self::Abnormal => 1006,
        }
    }
}

/// Invalid local Close arguments leave the endpoint open and output untouched.
pub struct SendCloseError<R> {
    pub endpoint: Endpoint<R, Open>,
    pub error: ProtocolError,
}

impl<R> fmt::Debug for SendCloseError<R> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("SendCloseError")
            .field("error", &self.error)
            .finish_non_exhaustive()
    }
}

impl<R> fmt::Display for SendCloseError<R> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.error.fmt(f)
    }
}

impl<R> core::error::Error for SendCloseError<R> {}

impl<R> Endpoint<R, Open> {
    pub(super) fn open(role: R, subprotocol: Option<String>, limits: Limits) -> Self {
        Self {
            role,
            subprotocol,
            max_message_size: limits.max_message_size,
            fragments: Fragments::Idle,
            state: PhantomData,
        }
    }
}

impl<R, S> Endpoint<R, S> {
    /// The protocol selected in the 101 response (RFC 6455 §4.1).
    ///
    /// ```
    /// # use stratalith_websocket::*;
    /// # let mut request = Vec::new();
    /// # let fields = OpeningHandshakeRequest::new("localhost", "/").unwrap();
    /// # ClientOpeningHandshake::start(fields, [0; 16], || [0; 4], Limits::default(), &mut request);
    /// # let server_handshake = ServerOpeningHandshake::read(&mut request.as_slice(), Limits::default(), &mut Vec::new()).unwrap().unwrap();
    /// # let mut server = server_handshake.accept(&[], &mut Vec::new());
    ///
    /// let selected = server.subprotocol();
    ///
    /// assert_eq!(selected, None);
    /// ```
    pub fn subprotocol(&self) -> Option<&str> {
        self.subprotocol.as_deref()
    }

    /// RFC 6455 §§7.1.4–7.2. Transport closure while awaiting any peer Close
    /// is abnormal, including after initiating the closing handshake.
    ///
    /// ```
    /// # use stratalith_websocket::*;
    /// # let mut request = Vec::new();
    /// # let fields = OpeningHandshakeRequest::new("localhost", "/").unwrap();
    /// # ClientOpeningHandshake::start(fields, [0; 16], || [0; 4], Limits::default(), &mut request);
    /// # let server_handshake = ServerOpeningHandshake::read(&mut request.as_slice(), Limits::default(), &mut Vec::new()).unwrap().unwrap();
    /// # let mut server = server_handshake.accept(&[], &mut Vec::new());
    ///
    /// let closed = server.transport_closed();
    ///
    /// assert_eq!(closed, Closed::Abnormal);
    /// ```
    pub fn transport_closed(self) -> Closed {
        Closed::Abnormal
    }
}

impl<R: Role> Endpoint<R, Open> {
    /// Appends one complete data frame (§§5.6, 6.1).
    ///
    /// ```
    /// # use stratalith_websocket::*;
    /// # let mut request = Vec::new();
    /// # let fields = OpeningHandshakeRequest::new("localhost", "/").unwrap();
    /// # ClientOpeningHandshake::start(fields, [0; 16], || [0; 4], Limits::default(), &mut request);
    /// # let server_handshake = ServerOpeningHandshake::read(&mut request.as_slice(), Limits::default(), &mut Vec::new()).unwrap().unwrap();
    /// # let mut server = server_handshake.accept(&[], &mut Vec::new());
    /// let mut out = Vec::new();
    ///
    /// server.send_message(&Message::Text("Hi".into()), &mut out);
    ///
    /// assert_eq!(out, b"\x81\x02Hi");
    /// ```
    pub fn send_message(&mut self, message: &Message, output: &mut Vec<u8>) {
        frame::write(
            output,
            true,
            message.opcode(),
            message.as_bytes(),
            self.role.masking_key(),
        );
    }

    /// RFC 6455 §5.4. Each frame contains at most `fragment_size` bytes.
    /// Even an empty message produces a final frame.
    ///
    /// ```
    /// # use stratalith_websocket::*;
    /// # let mut request = Vec::new();
    /// # let fields = OpeningHandshakeRequest::new("localhost", "/").unwrap();
    /// # ClientOpeningHandshake::start(fields, [0; 16], || [0; 4], Limits::default(), &mut request);
    /// # let server_handshake = ServerOpeningHandshake::read(&mut request.as_slice(), Limits::default(), &mut Vec::new()).unwrap().unwrap();
    /// # let mut server = server_handshake.accept(&[], &mut Vec::new());
    /// let mut out = Vec::new();
    ///
    /// server.send_fragmented(&Message::Text("ab".into()), 1.try_into().unwrap(), &mut out);
    ///
    /// assert_eq!(out, b"\x01\x01a\x80\x01b");
    /// ```
    pub fn send_fragmented(
        &mut self,
        message: &Message,
        fragment_size: NonZeroUsize,
        output: &mut Vec<u8>,
    ) {
        if message.as_bytes().len() <= fragment_size.get() {
            self.send_message(message, output);
            return;
        }
        let mut opcode = message.opcode();
        let mut chunks = message.as_bytes().chunks(fragment_size.get()).peekable();
        while let Some(payload) = chunks.next() {
            frame::write(
                output,
                chunks.peek().is_none(),
                opcode,
                payload,
                self.role.masking_key(),
            );
            opcode = Opcode::Continuation;
        }
    }

    /// Starts the closing handshake (§§5.5.1, 7.1.2). Code 1010 is for use
    /// by clients (§7.4.1). On a server that code returns the open endpoint
    /// in the error and leaves the output buffer intact.
    ///
    /// ```
    /// # use stratalith_websocket::*;
    /// # let mut request = Vec::new();
    /// # let fields = OpeningHandshakeRequest::new("localhost", "/").unwrap();
    /// # ClientOpeningHandshake::start(fields, [0; 16], || [0; 4], Limits::default(), &mut request);
    /// # let server_handshake = ServerOpeningHandshake::read(&mut request.as_slice(), Limits::default(), &mut Vec::new()).unwrap().unwrap();
    /// # let mut server = server_handshake.accept(&[], &mut Vec::new());
    /// let mut out = Vec::new();
    /// let status = CloseStatus::new(1000, "").unwrap();
    ///
    /// let closing = server.close(Some(&status), &mut out).unwrap();
    ///
    /// assert_eq!(out, [0x88, 2, 0x03, 0xe8]);
    /// ```
    pub fn close(
        mut self,
        status: Option<&CloseStatus>,
        output: &mut Vec<u8>,
    ) -> Result<Endpoint<R, Closing>, SendCloseError<R>> {
        if !Self::can_send_close_status(status) {
            return Err(SendCloseError {
                endpoint: self,
                error: ProtocolError::InvalidCloseCode,
            });
        }
        let payload = status.map(CloseStatus::payload).unwrap_or_default();
        self.write_control(ControlOpcode::Close, &payload, output);
        Ok(Endpoint {
            role: self.role,
            subprotocol: self.subprotocol,
            max_message_size: self.max_message_size,
            fragments: self.fragments,
            state: PhantomData,
        })
    }
}

impl<R: Role, S: ReceivingState> Endpoint<R, S> {
    /// Reads until an event, completion of the closing handshake, or the end of
    /// available input (RFC 6455 §§5.4, 7.1.2). Control frames can interrupt a
    /// fragmented message. On protocol failure, flush any Close frame in the
    /// output and close the transport (§7.1.7).
    ///
    /// ```
    /// # use stratalith_websocket::*;
    /// # let mut request = Vec::new();
    /// # let fields = OpeningHandshakeRequest::new("localhost", "/").unwrap();
    /// # ClientOpeningHandshake::start(fields, [0; 16], || [0; 4], Limits::default(), &mut request);
    /// # let server_handshake = ServerOpeningHandshake::read(&mut request.as_slice(), Limits::default(), &mut Vec::new()).unwrap().unwrap();
    /// # let mut server = server_handshake.accept(&[], &mut Vec::new());
    /// let mut frame = b"\x89\x81\0\0\0\0x".as_slice();
    /// let mut out = Vec::new();
    ///
    /// let read = server.receive(&mut frame, &mut out).unwrap();
    ///
    /// assert!(matches!(read, ReceiveProgress::Event { event: Event::Ping(p), .. } if p == b"x"));
    /// assert_eq!(out, b"\x8a\x01x");
    /// ```
    pub fn receive(
        mut self,
        input: &mut &[u8],
        output: &mut Vec<u8>,
    ) -> Result<ReceiveProgress<Self>, ProtocolError> {
        let incoming = self
            .fragments
            .receive(input, !R::IS_CLIENT, self.max_message_size);
        match incoming {
            Ok(None) => Ok(ReceiveProgress::Incomplete(self)),
            Ok(Some(Incoming::Event(event))) => {
                if let Event::Ping(payload) = &event {
                    // RFC 6455 §5.5.2: reply even after sending a local Close,
                    // until a Close has actually been received.
                    self.write_control(ControlOpcode::Pong, payload, output);
                }
                Ok(ReceiveProgress::Event {
                    endpoint: self,
                    event,
                })
            }
            Ok(Some(Incoming::Close { status, payload })) => {
                if !S::CLOSE_SENT {
                    // RFC 6455 §§5.5.1, 7.4.1. Echo the peer status unless it
                    // expresses a client-only extension requirement.
                    let reply = if Self::can_send_close_status(status.as_ref()) {
                        payload.as_slice()
                    } else {
                        &[]
                    };
                    self.write_control(ControlOpcode::Close, reply, output);
                }
                Ok(ReceiveProgress::ClosingHandshakeComplete(
                    ClosingHandshakeComplete {
                        peer_status: status,
                    },
                ))
            }
            Err(error) => {
                if !S::CLOSE_SENT {
                    self.write_control(
                        ControlOpcode::Close,
                        &error.status_code().to_be_bytes(),
                        output,
                    );
                }
                Err(error)
            }
        }
    }

    /// Sends a Ping carrying at most 125 bytes (§§5.5, 5.5.2).
    ///
    /// ```
    /// # use stratalith_websocket::*;
    /// # let mut request = Vec::new();
    /// # let fields = OpeningHandshakeRequest::new("localhost", "/").unwrap();
    /// # ClientOpeningHandshake::start(fields, [0; 16], || [0; 4], Limits::default(), &mut request);
    /// # let server_handshake = ServerOpeningHandshake::read(&mut request.as_slice(), Limits::default(), &mut Vec::new()).unwrap().unwrap();
    /// # let mut server = server_handshake.accept(&[], &mut Vec::new());
    /// let mut out = Vec::new();
    ///
    /// server.send_ping(b"hi", &mut out).unwrap();
    ///
    /// assert_eq!(out, b"\x89\x02hi");
    /// ```
    pub fn send_ping(&mut self, payload: &[u8], output: &mut Vec<u8>) -> Result<(), ProtocolError> {
        self.send_control(ControlOpcode::Ping, payload, output)
    }

    /// Sends an unsolicited Pong (§5.5.3). Replies to incoming Pings are automatic.
    ///
    /// ```
    /// # use stratalith_websocket::*;
    /// # let mut request = Vec::new();
    /// # let fields = OpeningHandshakeRequest::new("localhost", "/").unwrap();
    /// # ClientOpeningHandshake::start(fields, [0; 16], || [0; 4], Limits::default(), &mut request);
    /// # let server_handshake = ServerOpeningHandshake::read(&mut request.as_slice(), Limits::default(), &mut Vec::new()).unwrap().unwrap();
    /// # let mut server = server_handshake.accept(&[], &mut Vec::new());
    /// let mut out = Vec::new();
    ///
    /// server.send_pong(b"ok", &mut out).unwrap();
    ///
    /// assert_eq!(out, b"\x8a\x02ok");
    /// ```
    pub fn send_pong(&mut self, payload: &[u8], output: &mut Vec<u8>) -> Result<(), ProtocolError> {
        self.send_control(ControlOpcode::Pong, payload, output)
    }

    // RFC 6455 §7.4.1. Only a client sends 1010, including in a Close reply.
    fn can_send_close_status(status: Option<&CloseStatus>) -> bool {
        R::IS_CLIENT || status.is_none_or(|status| status.code() != 1010)
    }

    fn send_control(
        &mut self,
        opcode: ControlOpcode,
        payload: &[u8],
        output: &mut Vec<u8>,
    ) -> Result<(), ProtocolError> {
        if payload.len() > 125 {
            return Err(ProtocolError::ControlFrameTooLarge);
        }
        self.write_control(opcode, payload, output);
        Ok(())
    }

    fn write_control(&mut self, opcode: ControlOpcode, payload: &[u8], output: &mut Vec<u8>) {
        frame::write(
            output,
            true,
            Opcode::Control(opcode),
            payload,
            self.role.masking_key(),
        );
    }
}

#[cfg(test)]
mod tests {
    use super::{Endpoint, Server};
    use crate::{Limits, Message, ProtocolError};
    use alloc::vec::Vec;

    // RFC 6455 §5.5 sets the maximum payload for both Ping and Pong.
    #[test]
    fn oversized_local_control_frames_preserve_the_connection_and_output() {
        let mut server = Endpoint::open(Server, None, Limits::default());
        let mut output = Vec::new();

        let ping = server.send_ping(&[0; 126], &mut output);
        let pong = server.send_pong(&[0; 126], &mut output);
        server.send_message(&Message::Binary(Vec::new()), &mut output);

        assert_eq!(ping, Err(ProtocolError::ControlFrameTooLarge));
        assert_eq!(pong, Err(ProtocolError::ControlFrameTooLarge));
        assert_eq!(output, b"\x82\0");
    }
}
