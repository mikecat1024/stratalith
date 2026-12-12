//! RFC 6455 version 13, driven by byte slices and caller-owned output buffers.
//! A read advances the slice past complete protocol units. Keep the unconsumed
//! suffix, append the next transport bytes to it, and retry. Flush output in
//! order, including responses generated on receive or failure.
//!
//! The client supplies a random 16-byte nonce per opening handshake (§4.1) and a
//! source of fresh, unpredictable masking keys per frame (§5.3). Fixed values
//! in examples reproduce wire fixtures. No extensions are negotiated (§9.1).
//!
//! ```
//! use stratalith_websocket::*;
//! let mut request = Vec::new();
//! let mut response = Vec::new();
//! let client_handshake = ClientOpeningHandshake::start(
//!     OpeningHandshakeRequest::new("example.com", "/chat")?, *b"the sample nonce",
//!     || [0x37, 0xfa, 0x21, 0x3d], Limits::default(), &mut request,
//! );
//! let server_handshake =
//!     ServerOpeningHandshake::read(&mut request.as_slice(), Limits::default(), &mut response)?
//!         .expect("complete request");
//! let server = server_handshake.accept(&[], &mut response);
//! let progress = client_handshake.receive(&mut response.as_slice())?;
//! let ClientHandshakeProgress::Established(mut client) = progress
//!     else { panic!("complete response") };
//! let mut wire = Vec::new();
//!
//! client.send_message(&Message::Text("Hello".into()), &mut wire);
//! let received = server.receive(&mut wire.as_slice(), &mut Vec::new())?;
//!
//! assert!(matches!(received, ReceiveProgress::Event { event: Event::Message(Message::Text(s)), .. }
//!     if s == "Hello"));
//! # Ok::<(), Box<dyn std::error::Error>>(())
//! ```

#![no_std]
#![forbid(unsafe_code)]

extern crate alloc;

mod endpoint;
mod error;
mod frame;
mod handshake;
mod message;

pub use endpoint::{
    Client, Closed, Closing, ClosingHandshakeComplete, Endpoint, Open, ReceiveProgress,
    SendCloseError, Server,
};
pub use error::ProtocolError;
pub use handshake::{
    ClientHandshakeProgress, ClientOpeningHandshake, OpeningHandshakeError,
    OpeningHandshakeRequest, ServerOpeningHandshake,
};
pub use message::{CloseStatus, Event, Message};

/// Per-receiver limits in bytes (RFC 6455 §10.4). The message limit covers
/// both individual data frames and the sum of a message's fragments.
#[derive(Clone, Copy)]
pub struct Limits {
    /// Maximum incoming bytes for the opening handshake. The server counts the
    /// HTTP request head. The client counts all interim and final response heads.
    pub max_opening_handshake_size: usize,
    pub max_message_size: usize,
}

impl Default for Limits {
    /// Defaults to 16 KiB for HTTP headers and 16 MiB per incoming message.
    ///
    /// ```
    /// use stratalith_websocket::Limits;
    ///
    /// let limits = Limits::default();
    ///
    /// assert_eq!(limits.max_opening_handshake_size, 16 * 1024);
    /// assert_eq!(limits.max_message_size, 16 * 1024 * 1024);
    /// ```
    fn default() -> Self {
        Self {
            max_opening_handshake_size: 16 * 1024,
            max_message_size: 16 * 1024 * 1024,
        }
    }
}
