use stratalith_websocket::*;

use super::{REQUEST, RESPONSE, SAMPLE_MASKING_KEY, request, start_client_handshake};

// RFC 6455 §§4.1–4.2.2: HTTP fields are case insensitive and unordered.
#[test]
fn server_verifies_the_rfc_challenge_and_negotiates_an_offered_protocol() {
    let request = REQUEST
        .replace("/chat ", "https://[::1]:8080/chat?room=1 ")
        .replace("Upgrade: websocket", "upgrade: h2c, WeBSocKeT")
        .replace(
            "Connection: Upgrade",
            "Connection: keep-alive\r\nCONNECTION:\tUpGrAdE ",
        )
        .replace(
            "chat, superchat",
            "chat\r\nSec-WebSocket-Protocol: superchat",
        )
        .replace(
            "Host:",
            "Sec-WebSocket-Extensions: permessage-deflate; option=\"a\\b\", ext\r\nHost:",
        );
    let mut input = request.as_bytes();
    let mut output = Vec::new();

    let server_handshake = ServerOpeningHandshake::read(&mut input, Limits::default(), &mut output)
        .unwrap()
        .unwrap();
    let host = server_handshake.request().host().to_owned();
    let resource = server_handshake.request().resource_name().to_owned();
    let origin = server_handshake.request().origin().map(str::to_owned);
    let server = server_handshake.accept(&["superchat", "chat"], &mut output);

    assert_eq!(host, "[::1]:8080");
    assert_eq!(resource, "/chat?room=1");
    assert_eq!(origin.as_deref(), Some("http://example.com"));
    assert_eq!(server.subprotocol(), Some("chat"));
    assert_eq!(output, RESPONSE.as_bytes());
    assert!(input.is_empty());
}

// RFC 6455 §§4.1–4.2.1. Clearing optional fields omits them in the HTTP request.
#[test]
fn cleared_optional_fields_are_absent_from_the_opening_handshake() {
    let mut request = request();
    request.set_origin(None).unwrap();
    request.set_sec_websocket_protocol(&[]).unwrap();
    let mut wire = Vec::new();
    let mut reply = Vec::new();

    ClientOpeningHandshake::start(
        request,
        [0; 16],
        || SAMPLE_MASKING_KEY,
        Limits::default(),
        &mut wire,
    );
    let server = ServerOpeningHandshake::read(&mut wire.as_slice(), Limits::default(), &mut reply)
        .unwrap()
        .unwrap();

    assert_eq!(server.request().origin(), None);
    assert!(server.request().sec_websocket_protocol().is_empty());
}

// RFC 6455 §4.1 checks the specific challenge, not just a well-formed digest.
#[test]
fn client_emits_the_nonce_and_validates_the_corresponding_accept() {
    let mut out = Vec::new();
    let response = RESPONSE
        .replace("Upgrade: websocket", "UPGRADE: WebSocket")
        .replace("Connection: Upgrade", "connection: keep-alive,\r\n upgrade");
    let mut wire = response.into_bytes();
    wire.extend_from_slice(b"\x81\x00");
    let mut input = wire.as_slice();

    let client_handshake =
        start_client_handshake(|| SAMPLE_MASKING_KEY, Limits::default(), &mut out);
    let ClientHandshakeProgress::Established(client) =
        client_handshake.receive(&mut input).unwrap()
    else {
        panic!("complete response")
    };

    let request = str::from_utf8(&out).unwrap();
    assert!(request.starts_with("GET /chat HTTP/1.1\r\n"));
    assert!(request.contains("Sec-WebSocket-Key: dGhlIHNhbXBsZSBub25jZQ==\r\n"));
    assert!(request.contains("Origin: http://example.com\r\n"));
    assert!(request.contains("Sec-WebSocket-Protocol: chat, superchat\r\n"));
    assert_eq!(client.subprotocol(), Some("chat"));
    assert_eq!(input, b"\x81\x00");
}

// RFC 6455 §§4.1–4.2.2: an incomplete HTTP message cannot establish a connection.
#[test]
fn both_endpoints_can_retry_at_every_opening_handshake_byte_boundary() {
    let mut client_handshake =
        start_client_handshake(|| SAMPLE_MASKING_KEY, Limits::default(), &mut Vec::new());
    let mut output = Vec::new();
    for end in 0..REQUEST.len() {
        let prefix = &REQUEST.as_bytes()[..end];
        let mut input = prefix;

        let result =
            ServerOpeningHandshake::read(&mut input, Limits::default(), &mut output).unwrap();

        assert!(result.is_none());
        assert_eq!(input, prefix);
        assert!(output.is_empty());
    }
    for end in 0..RESPONSE.len() {
        let prefix = &RESPONSE.as_bytes()[..end];
        let mut input = prefix;

        let progress = client_handshake.receive(&mut input).unwrap();

        let ClientHandshakeProgress::Incomplete(next) = progress else {
            panic!("premature upgrade")
        };
        assert_eq!(input, prefix);
        client_handshake = next;
    }
    let mut full = RESPONSE.as_bytes();

    let result = client_handshake.receive(&mut full).unwrap();

    assert!(matches!(result, ClientHandshakeProgress::Established(_)));
    assert!(full.is_empty());
}

// RFC 6455 §§4.2.1, 4.3, 9.1, 11.3: reject invalid HTTP and handshake fields.
#[test]
fn malformed_opening_handshake_requests_receive_an_http_rejection() {
    for (original, invalid) in [
        ("GET ", "POST "),
        ("HTTP/1.1", "HTTP/1.0"),
        ("/chat ", "/chat#fragment "),
        ("server.example.com", ""),
        ("server.example.com", "localhost:abc"),
        ("Host:", "Host: localhost\r\nHost:"),
        ("Host:", "Bad Field: x\r\nHost:"),
        ("Upgrade: websocket", "Upgrade: h2c"),
        ("Connection: Upgrade", "Connection: xupgrade"),
        ("dGhlIHNhbXBsZSBub25jZQ==", "AAAA"),
        ("dGhlIHNhbXBsZSBub25jZQ==", "?GhlIHNhbXBsZSBub25jZQ=="),
        (
            "Sec-WebSocket-Key:",
            "Sec-WebSocket-Key: abc\r\nSec-WebSocket-Key:",
        ),
        (
            "Sec-WebSocket-Version: 13",
            "Sec-WebSocket-Version: 13\r\nSec-WebSocket-Version: 13",
        ),
        ("Sec-WebSocket-Version: 13", "Sec-WebSocket-Version: 013"),
        ("chat, superchat", "chat, chat"),
        ("chat, superchat", "bad token"),
        ("chat, superchat", ""),
        ("Origin: http://example.com", "Origin: bad origin"),
        ("Host:", "Sec-WebSocket-Extensions: ext; =value\r\nHost:"),
        ("Host:", "Sec-WebSocket-Extensions: ext; p=\"a b\"\r\nHost:"),
        (
            "Host:",
            "Sec-WebSocket-Extensions: ext; p=\"unclosed\r\nHost:",
        ),
    ] {
        let wire = REQUEST.replace(original, invalid);
        let mut output = Vec::new();

        let result =
            ServerOpeningHandshake::read(&mut wire.as_bytes(), Limits::default(), &mut output);

        assert!(result.is_err(), "{invalid:?}");
        assert!(output.starts_with(b"HTTP/1.1 400 "), "{invalid:?}");
    }
}

// RFC 6455 §4.2.2: the supported version accompanies the error response.
#[test]
fn unsupported_version_advertises_version_13() {
    let request = REQUEST.replace("Version: 13", "Version: 8");
    let mut output = Vec::new();

    let result =
        ServerOpeningHandshake::read(&mut request.as_bytes(), Limits::default(), &mut output);

    assert!(matches!(
        result,
        Err(OpeningHandshakeError::UnsupportedVersion)
    ));
    let response = str::from_utf8(&output).unwrap();
    assert!(response.starts_with("HTTP/1.1 426 "));
    assert!(response.contains("Sec-WebSocket-Version: 13\r\n"));
}

// RFC 6455 §§4.1, 9.1, 11.3: unsolicited selections and duplicate singleton
// fields cannot establish a connection.
#[test]
fn client_checks_each_required_field_and_the_negotiated_values() {
    for (original, invalid, expected) in [
        (
            "101 Switching Protocols",
            "403 Forbidden",
            OpeningHandshakeError::HttpStatus(403),
        ),
        ("HTTP/1.1", "HTTP/1.0", OpeningHandshakeError::InvalidHttp),
        (
            "Upgrade: websocket",
            "Upgrade: h2c, websocket",
            OpeningHandshakeError::InvalidField("Upgrade"),
        ),
        (
            "Connection: Upgrade",
            "Connection: keep-alive",
            OpeningHandshakeError::InvalidField("Connection"),
        ),
        (
            "s3pPLMBiTxaQ9kYGzzhZRbK+xOo=",
            "ICX+Yqv66kxgM0FcWaLWlFLwTAI=",
            OpeningHandshakeError::InvalidField("Sec-WebSocket-Accept"),
        ),
        (
            "Sec-WebSocket-Accept:",
            "Other-Accept:",
            OpeningHandshakeError::InvalidField("Sec-WebSocket-Accept"),
        ),
        (
            "Sec-WebSocket-Accept:",
            "Sec-WebSocket-Accept: extra\r\nSec-WebSocket-Accept:",
            OpeningHandshakeError::InvalidField("Sec-WebSocket-Accept"),
        ),
        (
            "Protocol: chat",
            "Protocol: CHAT",
            OpeningHandshakeError::InvalidField("Sec-WebSocket-Protocol"),
        ),
        (
            "Protocol: chat",
            "Protocol: chat, superchat",
            OpeningHandshakeError::InvalidField("Sec-WebSocket-Protocol"),
        ),
        (
            "Protocol: chat",
            "Protocol: chat\r\nSec-WebSocket-Protocol: chat",
            OpeningHandshakeError::InvalidField("Sec-WebSocket-Protocol"),
        ),
        (
            "Connection:",
            "Sec-WebSocket-Extensions: permessage-deflate\r\nConnection:",
            OpeningHandshakeError::InvalidField("Sec-WebSocket-Extensions"),
        ),
    ] {
        let wire = RESPONSE.replace(original, invalid);
        let client_handshake =
            start_client_handshake(|| SAMPLE_MASKING_KEY, Limits::default(), &mut Vec::new());

        let result = client_handshake.receive(&mut wire.as_bytes());

        assert_eq!(result.err(), Some(expected), "{invalid:?}");
    }
}

// RFC 6455 §§4.1, 4.2.2: the server may decline every offered subprotocol.
#[test]
fn omitted_subprotocol_is_accepted_by_both_roles() {
    let mut wire = Vec::new();
    let mut response = Vec::new();
    let client_handshake = ClientOpeningHandshake::start(
        request(),
        [0; 16],
        || SAMPLE_MASKING_KEY,
        Limits::default(),
        &mut wire,
    );
    let server_handshake =
        ServerOpeningHandshake::read(&mut wire.as_slice(), Limits::default(), &mut response)
            .unwrap()
            .unwrap();

    let server = server_handshake.accept(&["other"], &mut response);
    let ClientHandshakeProgress::Established(client) =
        client_handshake.receive(&mut response.as_slice()).unwrap()
    else {
        panic!("complete response")
    };

    assert_eq!(server.subprotocol(), None);
    assert_eq!(client.subprotocol(), None);
    assert!(
        !str::from_utf8(&response)
            .unwrap()
            .contains("Sec-WebSocket-Protocol")
    );
}

// RFC 6455 §§4.2.1, 10.4: the header limit excludes bytes following the upgrade.
#[test]
fn header_limit_is_checked_at_the_http_message_boundary() {
    let limits = Limits {
        max_opening_handshake_size: REQUEST.len(),
        ..Limits::default()
    };
    let mut wire = REQUEST.as_bytes().to_vec();
    wire.extend_from_slice(b"\x81\x80\0\0\0\0");
    let mut input = wire.as_slice();

    let result = ServerOpeningHandshake::read(&mut input, limits, &mut Vec::new()).unwrap();

    assert!(result.is_some());
    assert_eq!(input, b"\x81\x80\0\0\0\0");
}

// RFC 6455 §§4.1, 4.2.1, 10.4.
#[test]
fn oversized_opening_handshake_fails_even_without_a_terminator() {
    let limits = Limits {
        max_opening_handshake_size: 12,
        ..Limits::default()
    };
    let client_handshake = start_client_handshake(|| SAMPLE_MASKING_KEY, limits, &mut Vec::new());
    let mut response = Vec::new();

    let server_result =
        ServerOpeningHandshake::read(&mut &REQUEST.as_bytes()[..12], limits, &mut response);
    let client_result = client_handshake.receive(&mut &RESPONSE.as_bytes()[..12]);

    assert_eq!(
        server_result.err(),
        Some(OpeningHandshakeError::HeaderTooLarge)
    );
    assert_eq!(
        client_result.err(),
        Some(OpeningHandshakeError::HeaderTooLarge)
    );
    assert!(response.starts_with(b"HTTP/1.1 431 "));
}

// RFC 6455 §§4.1, 4.2.1: the frame boundary follows a completed HTTP upgrade.
// A request carrying content is declined before 101 (RFC 9110 §§7.8, 9.3.1).
#[test]
fn server_declines_an_upgrade_request_with_http_content() {
    for field in [
        "Content-Length: 1",
        "Content-Length: abc",
        "Transfer-Encoding: chunked",
    ] {
        let wire = REQUEST.replace("Host:", &format!("{field}\r\nHost:"));
        let mut out = Vec::new();

        let result =
            ServerOpeningHandshake::read(&mut wire.as_bytes(), Limits::default(), &mut out);

        assert!(matches!(
            result,
            Err(OpeningHandshakeError::InvalidField(_))
        ));
        assert!(out.starts_with(b"HTTP/1.1 400 "));
    }
}

// RFC 6455 §4.1 and RFC 9110 §15.2: consume complete interim responses,
// retain a partial 101 response, and wait for proof of the upgrade.
#[test]
fn interim_http_responses_preserve_the_pending_websocket_challenge() {
    let client_handshake =
        start_client_handshake(|| SAMPLE_MASKING_KEY, Limits::default(), &mut Vec::new());
    let mut input =
        b"HTTP/1.1 100 Continue\r\n\r\nHTTP/1.1 103 Early Hints\r\n\r\nHTTP/1.1 ".as_slice();

    let ClientHandshakeProgress::Incomplete(client_handshake) =
        client_handshake.receive(&mut input).unwrap()
    else {
        panic!("interim status established a connection")
    };
    let progress = client_handshake.receive(&mut RESPONSE.as_bytes()).unwrap();

    assert_eq!(input, b"HTTP/1.1 ");
    assert!(matches!(progress, ClientHandshakeProgress::Established(_)));
}

// RFC 6455 §§4.1, 10.4: the limit covers all interim and final response headers.
#[test]
fn interim_http_responses_count_toward_the_opening_handshake_limit() {
    let limits = Limits {
        max_opening_handshake_size: RESPONSE.len(),
        ..Limits::default()
    };
    let client_handshake = start_client_handshake(|| SAMPLE_MASKING_KEY, limits, &mut Vec::new());
    let wire = format!("HTTP/1.1 103 Early Hints\r\n\r\n{RESPONSE}");

    let result = client_handshake.receive(&mut wire.as_bytes());

    assert_eq!(result.err(), Some(OpeningHandshakeError::HeaderTooLarge));
}

// RFC 6455 §§4.1, 4.3, 9.1: skip null HTTP list members and ignore unknown
// fields, including HTTP obs-text bytes outside UTF-8.
#[test]
fn optional_http_fields_follow_the_list_and_field_value_grammar() {
    let mut wire = REQUEST
        .replace("Connection: Upgrade", "Connection: , keep-alive,, Upgrade,")
        .replace("chat, superchat", ", chat,, superchat,")
        .replace(
            "Host:",
            "Sec-WebSocket-Extensions: , ext,, other; p=v,\r\nHost:",
        )
        .into_bytes();
    wire.truncate(wire.len() - 2);
    wire.extend_from_slice(b"X-Other: \xff\r\n\r\n");

    let server_handshake =
        ServerOpeningHandshake::read(&mut wire.as_slice(), Limits::default(), &mut Vec::new())
            .unwrap()
            .unwrap();

    assert_eq!(
        server_handshake.request().sec_websocket_protocol(),
        ["chat", "superchat"]
    );
}

// RFC 6455 §§4.1–4.2.1: an invalid HTTP prefix cannot become a handshake
// by appending more bytes. Both roles reject it before the terminating CRLF.
#[test]
fn malformed_partial_http_input_fails_without_waiting_for_more_bytes() {
    for wire in [b"invalid\n".as_slice(), b"Bad\rX", b"Header: \0"] {
        let client_handshake =
            start_client_handshake(|| SAMPLE_MASKING_KEY, Limits::default(), &mut Vec::new());
        let mut out = Vec::new();
        let mut request_input = wire;
        let mut response_input = wire;

        let request = ServerOpeningHandshake::read(&mut request_input, Limits::default(), &mut out);
        let response = client_handshake.receive(&mut response_input);

        assert_eq!(request.err(), Some(OpeningHandshakeError::InvalidHttp));
        assert_eq!(response.err(), Some(OpeningHandshakeError::InvalidHttp));
        assert!(out.starts_with(b"HTTP/1.1 400 "));
    }
}
