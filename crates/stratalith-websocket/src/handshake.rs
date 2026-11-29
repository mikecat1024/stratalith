mod challenge;
mod fields;
mod http;
mod request;

use alloc::{format, string::String, vec::Vec};
use core::{fmt, str};

use self::challenge::{SecWebSocketAccept, SecWebSocketKey};
use self::fields::{check_version, valid_extension};
use self::http::Head;
pub use self::request::OpeningHandshakeRequest;
use crate::{Client, Endpoint, Limits, Open, Server};

/// Failure to construct or validate the opening handshake request or response
/// (RFC 6455 §§4.1–4.2.2).
#[derive(Debug, PartialEq, Eq)]
pub enum OpeningHandshakeError {
    InvalidHttp,
    InvalidResourceName,
    InvalidField(&'static str),
    HeaderTooLarge,
    UnsupportedVersion,
    /// Status of an HTTP response that declined the upgrade (§4.1).
    HttpStatus(u16),
}

impl fmt::Display for OpeningHandshakeError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::InvalidHttp => f.write_str("invalid HTTP opening handshake"),
            Self::InvalidResourceName => f.write_str("invalid WebSocket resource name"),
            Self::InvalidField(name) => write!(f, "missing or invalid {name} header"),
            Self::HeaderTooLarge => f.write_str("opening handshake exceeds the header limit"),
            Self::UnsupportedVersion => f.write_str("unsupported WebSocket version"),
            Self::HttpStatus(status) => {
                write!(f, "WebSocket upgrade declined with HTTP status {status}")
            }
        }
    }
}

impl core::error::Error for OpeningHandshakeError {}

/// Client waiting for the HTTP response to its opening handshake request
/// (RFC 6455 §4.1).
///
/// ```compile_fail,E0599
/// use stratalith_websocket::{ClientOpeningHandshake, Message};
/// fn premature_data<M: FnMut() -> [u8; 4]>(
///     mut client_handshake: ClientOpeningHandshake<M>,
///     out: &mut Vec<u8>,
/// ) {
///     client_handshake.send_message(&Message::Binary(vec![]), out);
/// }
/// ```
pub struct ClientOpeningHandshake<M> {
    masking_key: M,
    sec_websocket_accept: SecWebSocketAccept,
    sec_websocket_protocol: Vec<String>,
    limits: Limits,
}

/// Progress returned by [`ClientOpeningHandshake::receive`]. The client can
/// exchange messages once it validates the 101 response (RFC 6455 §4.1).
pub enum ClientHandshakeProgress<M> {
    Incomplete(ClientOpeningHandshake<M>),
    Established(Endpoint<Client<M>, Open>),
}

impl<M: FnMut() -> [u8; 4]> ClientOpeningHandshake<M> {
    /// Appends the request and retains the challenge for the server's response.
    /// Supply a fresh random nonce per connection (§4.1) and an unpredictable
    /// masking-key source (§5.3).
    ///
    /// ```
    /// use stratalith_websocket::*;
    /// let mut out = Vec::new();
    /// let request = OpeningHandshakeRequest::new("example.com", "/")?;
    ///
    /// let client_handshake = ClientOpeningHandshake::start(
    ///     request, *b"the sample nonce", || [0; 4], Limits::default(), &mut out,
    /// );
    ///
    /// assert!(str::from_utf8(&out)?.contains("Sec-WebSocket-Key: dGhlIHNhbXBsZSBub25jZQ==\r\n"));
    /// # Ok::<(), Box<dyn std::error::Error>>(())
    /// ```
    pub fn start(
        request: OpeningHandshakeRequest,
        nonce: [u8; 16],
        masking_key: M,
        limits: Limits,
        output: &mut Vec<u8>,
    ) -> Self {
        let key = SecWebSocketKey::from_nonce(nonce);
        let mut head = format!(
            "GET {} HTTP/1.1\r\nHost: {}\r\nUpgrade: websocket\r\nConnection: Upgrade\r\nSec-WebSocket-Key: {}\r\nSec-WebSocket-Version: 13\r\n",
            request.resource_name(),
            request.host(),
            key.as_str()
        );
        if let Some(origin) = request.origin() {
            head.push_str("Origin: ");
            head.push_str(origin);
            head.push_str("\r\n");
        }
        let sec_websocket_protocol = request.into_sec_websocket_protocol();
        if !sec_websocket_protocol.is_empty() {
            head.push_str("Sec-WebSocket-Protocol: ");
            head.push_str(&sec_websocket_protocol.join(", "));
            head.push_str("\r\n");
        }
        head.push_str("\r\n");
        output.extend_from_slice(head.as_bytes());
        Self {
            masking_key,
            sec_websocket_accept: key.accept(),
            sec_websocket_protocol,
            limits,
        }
    }

    /// RFC 6455 §4.1. Only a verified 101 response establishes the connection.
    /// An incomplete header stays in the caller's input buffer.
    ///
    /// ```
    /// use stratalith_websocket::*;
    /// let request = OpeningHandshakeRequest::new("localhost", "/")?;
    /// let client_handshake = ClientOpeningHandshake::start(
    ///     request, [0; 16], || [0; 4], Limits::default(), &mut Vec::new(),
    /// );
    /// let mut partial = b"HTTP/1.1 101".as_slice();
    ///
    /// let progress = client_handshake.receive(&mut partial)?;
    ///
    /// assert!(matches!(progress, ClientHandshakeProgress::Incomplete(_)));
    /// assert_eq!(partial, b"HTTP/1.1 101");
    /// # Ok::<(), OpeningHandshakeError>(())
    /// ```
    pub fn receive(
        mut self,
        input: &mut &[u8],
    ) -> Result<ClientHandshakeProgress<M>, OpeningHandshakeError> {
        let head = loop {
            let before = input.len();
            let Some(head) = Head::read(input, self.limits.max_opening_handshake_size)? else {
                return Ok(ClientHandshakeProgress::Incomplete(self));
            };
            match head.response_status()? {
                101 => break head,
                // RFC 6455 §4.1 delegates other statuses to HTTP. Interim
                // responses precede the final upgrade decision (RFC 9110 §15.2).
                100..=199 => self.limits.max_opening_handshake_size -= before - input.len(),
                status => return Err(OpeningHandshakeError::HttpStatus(status)),
            }
        };
        if !head.required("Upgrade")?.eq_ignore_ascii_case(b"websocket") {
            return Err(OpeningHandshakeError::InvalidField("Upgrade"));
        }
        head.check_connection_upgrade()?;
        if head.required("Sec-WebSocket-Accept")? != self.sec_websocket_accept.as_bytes() {
            return Err(OpeningHandshakeError::InvalidField("Sec-WebSocket-Accept"));
        }
        if head.values("Sec-WebSocket-Extensions").next().is_some() {
            return Err(OpeningHandshakeError::InvalidField(
                "Sec-WebSocket-Extensions",
            ));
        }
        let subprotocol = match head.single("Sec-WebSocket-Protocol")? {
            Some(selected) => Some(
                self.sec_websocket_protocol
                    .into_iter()
                    .find(|offered| offered.as_bytes() == selected)
                    .ok_or(OpeningHandshakeError::InvalidField(
                        "Sec-WebSocket-Protocol",
                    ))?,
            ),
            None => None,
        };
        Ok(ClientHandshakeProgress::Established(Endpoint::open(
            Client(self.masking_key),
            subprotocol,
            self.limits,
        )))
    }
}

/// Server holding a validated opening handshake request. The application can
/// check the resource and origin before [`Self::accept`] writes the 101 response
/// and returns an open endpoint (RFC 6455 §§4.2.1–4.2.2).
pub struct ServerOpeningHandshake {
    request: OpeningHandshakeRequest,
    sec_websocket_key: SecWebSocketKey,
    limits: Limits,
}

impl ServerOpeningHandshake {
    /// RFC 6455 §§4.2.1–4.2.2. On error, flush the appended HTTP rejection
    /// and close the transport.
    /// On incomplete input, consumes no bytes and emits no response.
    ///
    /// ```
    /// use stratalith_websocket::*;
    /// let mut input = b"GET / HTTP/1.1\r\n\r\n".as_slice();
    /// let mut output = Vec::new();
    ///
    /// let result = ServerOpeningHandshake::read(&mut input, Limits::default(), &mut output);
    ///
    /// assert!(result.is_err());
    /// assert!(output.starts_with(b"HTTP/1.1 400 "));
    /// ```
    pub fn read(
        input: &mut &[u8],
        limits: Limits,
        output: &mut Vec<u8>,
    ) -> Result<Option<Self>, OpeningHandshakeError> {
        let result = Head::read(input, limits.max_opening_handshake_size)
            .and_then(|head| head.map(|h| Self::from_head(&h, limits)).transpose());
        if let Err(error) = &result {
            let response: &[u8] = match error {
                OpeningHandshakeError::UnsupportedVersion => {
                    b"HTTP/1.1 426 Upgrade Required\r\nUpgrade: websocket\r\nSec-WebSocket-Version: 13\r\nConnection: Upgrade, close"
                }
                OpeningHandshakeError::HeaderTooLarge => b"HTTP/1.1 431 Request Header Fields Too Large\r\nConnection: close",
                _ => b"HTTP/1.1 400 Bad Request\r\nConnection: close",
            };
            output.extend_from_slice(response);
            output.extend_from_slice(b"\r\nContent-Length: 0\r\n\r\n");
        }
        result
    }

    fn from_head(head: &Head<'_>, limits: Limits) -> Result<Self, OpeningHandshakeError> {
        let target = head.request_target()?;
        let host = field_text(head.required("Host")?, "Host")?;
        let mut request = OpeningHandshakeRequest::from_target(target, host)?;
        head.check_request_upgrade()?;
        head.check_connection_upgrade()?;
        let sec_websocket_key = SecWebSocketKey::parse(head.required("Sec-WebSocket-Key")?)
            .ok_or(OpeningHandshakeError::InvalidField("Sec-WebSocket-Key"))?;
        check_version(head.required("Sec-WebSocket-Version")?)?;
        let origin = head
            .single("Origin")?
            .map(|value| field_text(value, "Origin"))
            .transpose()?;
        request.set_origin(origin)?;
        let protocols = head
            .list("Sec-WebSocket-Protocol")?
            .map(|value| field_text(value, "Sec-WebSocket-Protocol"))
            .collect::<Result<Vec<_>, _>>()?;
        request.set_sec_websocket_protocol(&protocols)?;
        if !head.list("Sec-WebSocket-Extensions")?.all(valid_extension) {
            return Err(OpeningHandshakeError::InvalidField(
                "Sec-WebSocket-Extensions",
            ));
        }
        Ok(Self {
            request,
            sec_websocket_key,
            limits,
        })
    }

    /// Inspect the authority, resource, origin, and offered subprotocols (§4.2.2).
    /// To decline the request, drop the handshake and send the application's HTTP response.
    ///
    /// ```
    /// # use stratalith_websocket::*;
    /// # let mut wire = Vec::new();
    /// # let fields = OpeningHandshakeRequest::new("localhost", "/chat").unwrap();
    /// # ClientOpeningHandshake::start(fields, [0; 16], || [0; 4], Limits::default(), &mut wire);
    /// # let server_handshake = ServerOpeningHandshake::read(&mut wire.as_slice(), Limits::default(), &mut Vec::new()).unwrap().unwrap();
    ///
    /// let request = server_handshake.request();
    ///
    /// assert_eq!(request.resource_name(), "/chat");
    /// ```
    pub fn request(&self) -> &OpeningHandshakeRequest {
        &self.request
    }

    /// Appends a 101 response and selects the first client-preferred protocol
    /// in the supported list, if any (RFC 6455 §4.2.2).
    ///
    /// ```
    /// use stratalith_websocket::*;
    /// let mut request = Vec::new();
    /// ClientOpeningHandshake::start(
    ///     OpeningHandshakeRequest::new("localhost", "/")?, [0; 16], || [0; 4],
    ///     Limits::default(), &mut request,
    /// );
    /// let mut out = Vec::new();
    /// let server_handshake =
    ///     ServerOpeningHandshake::read(&mut request.as_slice(), Limits::default(), &mut out)?.unwrap();
    ///
    /// let server = server_handshake.accept(&[], &mut out);
    ///
    /// assert!(out.starts_with(b"HTTP/1.1 101 "));
    /// assert_eq!(server.subprotocol(), None);
    /// # Ok::<(), OpeningHandshakeError>(())
    /// ```
    pub fn accept(
        self,
        supported_protocols: &[&str],
        output: &mut Vec<u8>,
    ) -> Endpoint<Server, Open> {
        let subprotocol = self
            .request
            .into_sec_websocket_protocol()
            .into_iter()
            .find(|p| supported_protocols.contains(&p.as_str()));
        output.extend_from_slice(b"HTTP/1.1 101 Switching Protocols\r\nUpgrade: websocket\r\nConnection: Upgrade\r\nSec-WebSocket-Accept: ");
        output.extend_from_slice(self.sec_websocket_key.accept().as_bytes());
        output.extend_from_slice(b"\r\n");
        if let Some(protocol) = &subprotocol {
            output.extend_from_slice(b"Sec-WebSocket-Protocol: ");
            output.extend_from_slice(protocol.as_bytes());
            output.extend_from_slice(b"\r\n");
        }
        output.extend_from_slice(b"\r\n");
        Endpoint::open(Server, subprotocol, self.limits)
    }
}

fn field_text<'a>(bytes: &'a [u8], field: &'static str) -> Result<&'a str, OpeningHandshakeError> {
    str::from_utf8(bytes).map_err(|_| OpeningHandshakeError::InvalidField(field))
}
