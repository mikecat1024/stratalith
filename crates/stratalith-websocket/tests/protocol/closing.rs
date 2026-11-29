use stratalith_websocket::*;

use super::{SAMPLE_MASKING_KEY, client, server};

// RFC 6455 §§5.5.1, 7.1.5–7.1.6: simultaneous closes report the first
// status received from the peer, which can differ between the endpoints.
#[test]
fn simultaneous_close_preserves_the_peer_status_and_sends_no_second_close() {
    let client = client(|| SAMPLE_MASKING_KEY, Limits::default());
    let server = server(Limits::default());
    let client_status = CloseStatus::new(4000, "tab closed").unwrap();
    let server_status = CloseStatus::new(1001, "going away").unwrap();
    let mut to_server = Vec::new();
    let mut to_client = Vec::new();
    let mut replies = Vec::new();

    let client = client.close(Some(&client_status), &mut to_server).unwrap();
    let server = server.close(Some(&server_status), &mut to_client).unwrap();
    let ReceiveProgress::ClosingHandshakeComplete(client) = client
        .receive(&mut to_client.as_slice(), &mut replies)
        .unwrap()
    else {
        panic!("server Close")
    };
    let ReceiveProgress::ClosingHandshakeComplete(server) = server
        .receive(&mut to_server.as_slice(), &mut replies)
        .unwrap()
    else {
        panic!("client Close")
    };
    let client_closed = client.transport_closed();
    let server_closed = server.transport_closed();

    assert_eq!(client_closed, Closed::Clean(Some(server_status)));
    assert_eq!(server_closed, Closed::Clean(Some(client_status)));
    assert!(replies.is_empty());
}

// RFC 6455 §§5.5.1–5.5.2: a local Close alone doesn't suppress required Pongs.
#[test]
fn closing_endpoint_replies_to_ping_until_it_receives_a_close() {
    let server = server(Limits::default())
        .close(None, &mut Vec::new())
        .unwrap();
    let mut frames = b"\x89\x81\0\0\0\0x\x88\x80\0\0\0\0".as_slice();
    let mut replies = Vec::new();

    let ReceiveProgress::Event {
        endpoint: server,
        event,
    } = server.receive(&mut frames, &mut replies).unwrap()
    else {
        panic!("Ping")
    };
    let ReceiveProgress::ClosingHandshakeComplete(done) =
        server.receive(&mut frames, &mut replies).unwrap()
    else {
        panic!("Close")
    };
    let closed = done.transport_closed();

    assert_eq!(event, Event::Ping(vec![b'x']));
    assert_eq!(replies, b"\x8a\x01x");
    assert_eq!(closed.code(), 1005);
}

// RFC 6455 §§7.1.4–7.1.5, 7.2: loss of transport without a peer Close is abnormal.
#[test]
fn eof_in_an_open_or_closing_connection_reports_1006() {
    let server = server(Limits::default());
    let mut partial = b"\x01\x81\0\0\0\0a\x80\x81".as_slice();
    let ReceiveProgress::Incomplete(server) =
        server.receive(&mut partial, &mut Vec::new()).unwrap()
    else {
        panic!("partial message")
    };
    let client = client(|| SAMPLE_MASKING_KEY, Limits::default())
        .close(None, &mut Vec::new())
        .unwrap();

    let open_loss = server.transport_closed();
    let closing_loss = client.transport_closed();

    assert_eq!(open_loss.code(), 1006);
    assert_eq!(closing_loss, Closed::Abnormal);
    assert_eq!(closing_loss.code(), 1006);
}

// RFC 6455 §§5.4, 5.5.1, 7.1.4: a peer Close interrupts an unfinished
// message. Bytes following it belong to the transport shutdown.
#[test]
fn peer_close_interrupts_fragments_and_is_answered_once() {
    let client = client(|| [0; 4], Limits::default());
    let expected = CloseStatus::new(1000, "ok").unwrap();
    let mut frames = b"\x01\x01\xf0\x88\x04\x03\xe8ok\x80\0".as_slice();
    let mut reply = Vec::new();

    let ReceiveProgress::ClosingHandshakeComplete(done) =
        client.receive(&mut frames, &mut reply).unwrap()
    else {
        panic!("peer Close")
    };
    let closed = done.transport_closed();

    assert_eq!(frames, b"\x80\0");
    assert_eq!(reply, b"\x88\x84\0\0\0\0\x03\xe8ok");
    assert_eq!(closed, Closed::Clean(Some(expected)));
}

// RFC 6455 §§5.5.1, 7.4.1. A server can retry after a local attempt to send 1010.
#[test]
fn server_can_retry_after_rejecting_the_client_only_close_code() {
    let server = server(Limits::default());
    let status = CloseStatus::new(1010, "missing extension").unwrap();
    let mut out = b"prefix".to_vec();

    let Err(rejected) = server.close(Some(&status), &mut out) else {
        panic!("server sent 1010")
    };
    let _ = rejected.endpoint.close(None, &mut out).unwrap();

    assert_eq!(rejected.error, ProtocolError::InvalidCloseCode);
    assert_eq!(out, b"prefix\x88\0");
}

// RFC 6455 §7.4.1: 1010 is a client's missing-extension status.
#[test]
fn server_records_client_1010_and_responds_with_an_empty_close() {
    let server = server(Limits::default());
    let client = client(|| SAMPLE_MASKING_KEY, Limits::default());
    let status = CloseStatus::new(1010, "missing extension").unwrap();
    let mut wire = Vec::new();
    let mut reply = Vec::new();

    let _ = client.close(Some(&status), &mut wire).unwrap();
    let ReceiveProgress::ClosingHandshakeComplete(server) =
        server.receive(&mut wire.as_slice(), &mut reply).unwrap()
    else {
        panic!("Close")
    };
    let closed = server.transport_closed();

    assert_eq!(closed, Closed::Clean(Some(status)));
    assert_eq!(reply, b"\x88\0");
}

// RFC 6455 §§5.5.1, 7.1.7: a terminal error after sending Close must not
// send another Close or allow subsequent peer data to be processed.
#[test]
fn protocol_failure_after_local_close_produces_no_duplicate_reply() {
    let client = client(|| SAMPLE_MASKING_KEY, Limits::default())
        .close(None, &mut Vec::new())
        .unwrap();
    let mut reply = Vec::new();

    let result = client.receive(&mut b"\x8f\x00".as_slice(), &mut reply);

    assert_eq!(result.err(), Some(ProtocolError::ReservedOpcode));
    assert!(reply.is_empty());
}
