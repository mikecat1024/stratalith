mod closing;
mod frames;
mod opening;

use stratalith_websocket::*;

// RFC 6455 §§1.3, 4.2.2 and 5.7. Independent wire fixtures exercise both
// endpoints without relying on one endpoint to generate the other's oracle.
const REQUEST: &str = concat!(
    "GET /chat HTTP/1.1\r\n",
    "Host: server.example.com\r\n",
    "Upgrade: websocket\r\n",
    "Connection: Upgrade\r\n",
    "Sec-WebSocket-Key: dGhlIHNhbXBsZSBub25jZQ==\r\n",
    "Origin: http://example.com\r\n",
    "Sec-WebSocket-Protocol: chat, superchat\r\n",
    "Sec-WebSocket-Version: 13\r\n\r\n",
);
const RESPONSE: &str = concat!(
    "HTTP/1.1 101 Switching Protocols\r\n",
    "Upgrade: websocket\r\n",
    "Connection: Upgrade\r\n",
    "Sec-WebSocket-Accept: s3pPLMBiTxaQ9kYGzzhZRbK+xOo=\r\n",
    "Sec-WebSocket-Protocol: chat\r\n\r\n",
);
const SAMPLE_MASKING_KEY: [u8; 4] = [0x37, 0xfa, 0x21, 0x3d];

fn request() -> OpeningHandshakeRequest {
    let mut request = OpeningHandshakeRequest::new("server.example.com", "/chat").unwrap();
    request.set_origin(Some("http://example.com")).unwrap();
    request
        .set_sec_websocket_protocol(&["chat", "superchat"])
        .unwrap();
    request
}

fn start_client_handshake<M: FnMut() -> [u8; 4]>(
    masking_key: M,
    limits: Limits,
    output: &mut Vec<u8>,
) -> ClientOpeningHandshake<M> {
    ClientOpeningHandshake::start(request(), *b"the sample nonce", masking_key, limits, output)
}

fn client<M: FnMut() -> [u8; 4]>(masking_key: M, limits: Limits) -> Endpoint<Client<M>, Open> {
    let client_handshake = start_client_handshake(masking_key, limits, &mut Vec::new());
    let ClientHandshakeProgress::Established(client) =
        client_handshake.receive(&mut RESPONSE.as_bytes()).unwrap()
    else {
        panic!("complete response")
    };
    client
}

fn server(limits: Limits) -> Endpoint<Server, Open> {
    let mut out = Vec::new();
    let server_handshake = ServerOpeningHandshake::read(&mut REQUEST.as_bytes(), limits, &mut out)
        .unwrap()
        .unwrap();
    server_handshake.accept(&["chat"], &mut out)
}

// RFC 6455 §§4–7: the public interfaces drive both roles entirely in memory.
#[test]
fn peers_exchange_text_and_binary_and_complete_the_closing_handshake() {
    let status = CloseStatus::new(1000, "完了").unwrap();
    let mut to_server = Vec::new();
    let mut to_client = Vec::new();
    let client_handshake =
        start_client_handshake(|| SAMPLE_MASKING_KEY, Limits::default(), &mut to_server);
    let server_handshake =
        ServerOpeningHandshake::read(&mut to_server.as_slice(), Limits::default(), &mut to_client)
            .unwrap()
            .unwrap();
    let server = server_handshake.accept(&["superchat", "chat"], &mut to_client);
    let ClientHandshakeProgress::Established(mut client) =
        client_handshake.receive(&mut to_client.as_slice()).unwrap()
    else {
        panic!("complete response")
    };
    to_server.clear();
    to_client.clear();

    client.send_message(&Message::Text("こんにちは".into()), &mut to_server);
    let ReceiveProgress::Event {
        endpoint: mut server,
        event: at_server,
    } = server
        .receive(&mut to_server.as_slice(), &mut to_client)
        .unwrap()
    else {
        panic!("text message")
    };
    server.send_message(&Message::Binary(vec![0xff, 0]), &mut to_client);
    let ReceiveProgress::Event {
        endpoint: client,
        event: at_client,
    } = client
        .receive(&mut to_client.as_slice(), &mut Vec::new())
        .unwrap()
    else {
        panic!("binary message")
    };
    let mut close = Vec::new();
    let closing = client.close(Some(&status), &mut close).unwrap();
    let mut reply = Vec::new();
    let ReceiveProgress::ClosingHandshakeComplete(server_done) =
        server.receive(&mut close.as_slice(), &mut reply).unwrap()
    else {
        panic!("client Close")
    };
    let ReceiveProgress::ClosingHandshakeComplete(client_done) = closing
        .receive(&mut reply.as_slice(), &mut Vec::new())
        .unwrap()
    else {
        panic!("server Close")
    };
    let server_closed = server_done.transport_closed();
    let client_closed = client_done.transport_closed();

    assert_eq!(
        at_server,
        Event::Message(Message::Text("こんにちは".into()))
    );
    assert_eq!(at_client, Event::Message(Message::Binary(vec![0xff, 0])));
    assert_eq!(client_closed, Closed::Clean(Some(status)));
    assert_eq!(server_closed, client_closed);
}
