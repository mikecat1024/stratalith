use alloc::{collections::BTreeSet, format, string::String, vec::Vec};

use super::OpeningHandshakeError;
use super::fields::{valid_host, valid_origin, valid_resource_name};
use super::http::is_token;

/// Application-supplied fields of the opening handshake request (RFC 6455 §§3, 4.1, 4.3).
/// The server exposes the same fields through [`super::ServerOpeningHandshake::request`].
///
/// ```compile_fail,E0616
/// use stratalith_websocket::OpeningHandshakeRequest;
/// let mut request = OpeningHandshakeRequest::new("example.com", "/").unwrap();
///
/// request.resource_name = "invalid path".into();
/// ```
pub struct OpeningHandshakeRequest {
    host: String,
    resource_name: String,
    origin: Option<String>,
    sec_websocket_protocol: Vec<String>,
}

impl OpeningHandshakeRequest {
    /// Requires a valid authority and an absolute path with an optional query
    /// (RFC 6455 §§3, 4.1). The initial request omits the optional headers.
    ///
    /// ```
    /// use stratalith_websocket::OpeningHandshakeRequest;
    /// let path = "/chat?room=1";
    ///
    /// let request = OpeningHandshakeRequest::new("example.com", path)?;
    ///
    /// assert_eq!(request.resource_name(), path);
    /// assert_eq!(request.origin(), None);
    /// assert!(request.sec_websocket_protocol().is_empty());
    /// # Ok::<(), stratalith_websocket::OpeningHandshakeError>(())
    /// ```
    pub fn new(host: &str, resource_name: &str) -> Result<Self, OpeningHandshakeError> {
        if !valid_host(host) {
            return Err(OpeningHandshakeError::InvalidField("Host"));
        }
        if !valid_resource_name(resource_name) {
            return Err(OpeningHandshakeError::InvalidResourceName);
        }
        Ok(Self {
            host: host.into(),
            resource_name: resource_name.into(),
            origin: None,
            sec_websocket_protocol: Vec::new(),
        })
    }

    /// An absolute request URI supplies the effective authority (RFC 9112 §3.2.2).
    ///
    /// ```
    /// use stratalith_websocket::OpeningHandshakeRequest;
    /// let request = OpeningHandshakeRequest::new("[::1]:8080", "/")?;
    ///
    /// let host = request.host();
    ///
    /// assert_eq!(host, "[::1]:8080");
    /// # Ok::<(), stratalith_websocket::OpeningHandshakeError>(())
    /// ```
    pub fn host(&self) -> &str {
        &self.host
    }

    /// Preserves the path's percent encoding and any query (RFC 6455 §3).
    ///
    /// ```
    /// use stratalith_websocket::OpeningHandshakeRequest;
    /// let request = OpeningHandshakeRequest::new("localhost", "/a%20b?q=1")?;
    ///
    /// let resource = request.resource_name();
    ///
    /// assert_eq!(resource, "/a%20b?q=1");
    /// # Ok::<(), stratalith_websocket::OpeningHandshakeError>(())
    /// ```
    pub fn resource_name(&self) -> &str {
        &self.resource_name
    }

    /// A serialized `null` origin is present on the wire (RFC 6454 §7).
    ///
    /// ```
    /// use stratalith_websocket::OpeningHandshakeRequest;
    /// let mut request = OpeningHandshakeRequest::new("localhost", "/")?;
    /// request.set_origin(Some("null"))?;
    ///
    /// let origin = request.origin();
    ///
    /// assert_eq!(origin, Some("null"));
    /// # Ok::<(), stratalith_websocket::OpeningHandshakeError>(())
    /// ```
    pub fn origin(&self) -> Option<&str> {
        self.origin.as_deref()
    }

    /// Browser clients must supply their serialized origin (RFC 6455 §4.1,
    /// RFC 6454 §7). `None` omits Origin. An invalid value preserves the
    /// previous origin.
    ///
    /// ```
    /// use stratalith_websocket::{OpeningHandshakeError, OpeningHandshakeRequest};
    /// let mut request = OpeningHandshakeRequest::new("localhost", "/")?;
    /// request.set_origin(Some("https://example.com"))?;
    ///
    /// let result = request.set_origin(Some("https://example.com\r\n"));
    ///
    /// assert_eq!(result, Err(OpeningHandshakeError::InvalidField("Origin")));
    /// assert_eq!(request.origin(), Some("https://example.com"));
    /// # Ok::<(), OpeningHandshakeError>(())
    /// ```
    pub fn set_origin(&mut self, origin: Option<&str>) -> Result<(), OpeningHandshakeError> {
        if origin.is_some_and(|value| !valid_origin(value)) {
            return Err(OpeningHandshakeError::InvalidField("Origin"));
        }
        self.origin = origin.map(String::from);
        Ok(())
    }

    /// Offers are in client preference order (RFC 6455 §4.1).
    ///
    /// ```
    /// use stratalith_websocket::OpeningHandshakeRequest;
    /// let mut request = OpeningHandshakeRequest::new("localhost", "/")?;
    /// request.set_sec_websocket_protocol(&["chat.v2", "chat.v1"])?;
    ///
    /// let offers = request.sec_websocket_protocol();
    ///
    /// assert_eq!(offers, ["chat.v2", "chat.v1"]);
    /// # Ok::<(), stratalith_websocket::OpeningHandshakeError>(())
    /// ```
    pub fn sec_websocket_protocol(&self) -> &[String] {
        &self.sec_websocket_protocol
    }

    /// Replaces the offer with distinct, case-sensitive tokens. An invalid
    /// token or duplicate leaves the previous offer intact. An empty list
    /// omits Sec-WebSocket-Protocol (RFC 6455 §§4.1, 4.3).
    ///
    /// ```
    /// use stratalith_websocket::OpeningHandshakeRequest;
    /// let mut request = OpeningHandshakeRequest::new("localhost", "/")?;
    ///
    /// request.set_sec_websocket_protocol(&["chat", "Chat"])?;
    ///
    /// assert_eq!(request.sec_websocket_protocol(), ["chat", "Chat"]);
    /// # Ok::<(), stratalith_websocket::OpeningHandshakeError>(())
    /// ```
    pub fn set_sec_websocket_protocol(
        &mut self,
        protocols: &[&str],
    ) -> Result<(), OpeningHandshakeError> {
        let mut unique = BTreeSet::new();
        for &protocol in protocols {
            if !is_token(protocol.as_bytes()) || !unique.insert(protocol) {
                return Err(OpeningHandshakeError::InvalidField(
                    "Sec-WebSocket-Protocol",
                ));
            }
        }
        self.sec_websocket_protocol = protocols.iter().copied().map(String::from).collect();
        Ok(())
    }

    pub(super) fn into_sec_websocket_protocol(self) -> Vec<String> {
        self.sec_websocket_protocol
    }

    // RFC 6455 §§3, 4.2.1 and RFC 9112 §3.2.2. An absolute HTTP(S) URI
    // supplies the effective authority. Its separate Host header must also parse.
    pub(super) fn from_target(target: &str, host: &str) -> Result<Self, OpeningHandshakeError> {
        if target.starts_with('/') {
            return Self::new(host, target);
        }
        let (scheme, rest) = target
            .split_once("://")
            .ok_or(OpeningHandshakeError::InvalidResourceName)?;
        if !scheme.eq_ignore_ascii_case("http") && !scheme.eq_ignore_ascii_case("https") {
            return Err(OpeningHandshakeError::InvalidResourceName);
        }
        if !valid_host(host) {
            return Err(OpeningHandshakeError::InvalidField("Host"));
        }
        let path = rest.find(['/', '?']).unwrap_or(rest.len());
        let (authority, suffix) = rest.split_at(path);
        if suffix.starts_with('/') {
            Self::new(authority, suffix)
        } else {
            Self::new(authority, &format!("/{suffix}"))
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{OpeningHandshakeError, OpeningHandshakeRequest};

    // RFC 6455 §§3, 4.1.
    #[test]
    fn invalid_authority_or_resource_name_fails_at_construction() {
        let cases = [
            ("a\r\nb", "/", OpeningHandshakeError::InvalidField("Host")),
            (
                "localhost",
                "/%xy",
                OpeningHandshakeError::InvalidResourceName,
            ),
        ];

        for (host, resource, expected) in cases {
            let result = OpeningHandshakeRequest::new(host, resource);

            assert_eq!(result.err(), Some(expected));
        }
    }

    // RFC 6455 §§4.1, 4.3.
    #[test]
    fn invalid_subprotocol_replacement_preserves_the_entire_previous_offer() {
        for invalid in ["", "bad token", "chat"] {
            let mut request = OpeningHandshakeRequest::new("localhost", "/").unwrap();
            request.set_sec_websocket_protocol(&["one", "two"]).unwrap();

            let result = request.set_sec_websocket_protocol(&["chat", invalid]);

            assert_eq!(
                result,
                Err(OpeningHandshakeError::InvalidField(
                    "Sec-WebSocket-Protocol"
                ))
            );
            assert_eq!(request.sec_websocket_protocol(), ["one", "two"]);
        }
    }

    // RFC 6455 §§3, 4.2.1 and RFC 9112 §3.2.2.
    #[test]
    fn absolute_request_uses_its_authority_and_normalizes_an_empty_path() {
        for (target, expected_path) in [
            ("http://[::1]:8080", "/"),
            ("http://[::1]:8080?q=%20", "/?q=%20"),
            ("http://[::1]:8080/x", "/x"),
        ] {
            let host = "proxy.example.com";

            let request = OpeningHandshakeRequest::from_target(target, host).unwrap();

            assert_eq!(request.host(), "[::1]:8080");
            assert_eq!(request.resource_name(), expected_path);
        }
    }

    // RFC 6455 §§3, 4.2.1 and RFC 9112 §3.2.2. An absolute target cannot
    // bypass the syntax checks on either authority or the normalized path.
    #[test]
    fn absolute_request_rejects_invalid_authorities_and_queries() {
        let cases = [
            (
                "https://example.com",
                "bad:port",
                OpeningHandshakeError::InvalidField("Host"),
            ),
            (
                "https://bad:port",
                "proxy",
                OpeningHandshakeError::InvalidField("Host"),
            ),
            (
                "https://example.com?q=%xy",
                "proxy",
                OpeningHandshakeError::InvalidResourceName,
            ),
        ];

        for (target, host, expected) in cases {
            let result = OpeningHandshakeRequest::from_target(target, host);

            assert_eq!(result.err(), Some(expected));
        }
    }
}
