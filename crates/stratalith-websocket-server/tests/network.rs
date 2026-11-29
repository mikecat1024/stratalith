use std::io::{self, BufRead, BufReader, Read, Write};
use std::net::{Shutdown, TcpListener, TcpStream};
use std::sync::mpsc;
use std::thread::JoinHandle;
use std::time::Duration;
use stratalith_websocket_server::{Connection, Limits, Message, Sender, accept};

// The challenge and the masked "Hello" are the RFC 6455 §§1.3, 5.7 examples.
const REQUEST: &[u8] = b"GET /chat HTTP/1.1\r\nHost: server.example.com\r\nUpgrade: websocket\r\nConnection: Upgrade\r\nSec-WebSocket-Key: dGhlIHNhbXBsZSBub25jZQ==\r\nSec-WebSocket-Version: 13\r\n\r\n";
const HELLO: &[u8] = b"\x81\x85\x37\xfa\x21\x3d\x7f\x9f\x4d\x51\x58";
const CLOSE: &[u8] = b"\x88\x82\x01\x02\x03\x04\x02\xea"; // 1000, normal closure
const TIMEOUT: Duration = Duration::from_secs(12);

struct Client {
    wire: BufReader<TcpStream>,
    worker: JoinHandle<io::Result<()>>,
}

impl Client {
    fn connect(
        listener: &TcpListener,
        handler: impl FnOnce(&mut Connection) -> io::Result<()> + Send + 'static,
    ) -> Self {
        let stream = TcpStream::connect(listener.local_addr().unwrap()).unwrap();
        stream.set_read_timeout(Some(TIMEOUT)).unwrap();
        stream.set_write_timeout(Some(TIMEOUT)).unwrap();
        let worker = accept(listener, Limits::default(), handler).unwrap();
        Self {
            wire: BufReader::new(stream),
            worker,
        }
    }

    fn send(&mut self, bytes: &[u8]) {
        self.wire.get_mut().write_all(bytes).unwrap();
    }

    fn headers(&mut self) -> String {
        let mut headers = String::new();
        while self.wire.read_line(&mut headers).unwrap() > 2 {}
        headers
    }

    fn upgrade(&mut self) {
        self.send(REQUEST);
        assert!(self.headers().starts_with("HTTP/1.1 101 "));
    }

    fn read(&mut self, size: usize) -> Vec<u8> {
        let mut bytes = vec![0; size];
        self.wire.read_exact(&mut bytes).unwrap();
        bytes
    }

    fn until_eof(&mut self) -> Vec<u8> {
        let mut bytes = Vec::new();
        self.wire.read_to_end(&mut bytes).unwrap();
        bytes
    }
}

fn listen() -> TcpListener {
    TcpListener::bind(("127.0.0.1", 0)).unwrap()
}

fn echo(connection: &mut Connection) -> io::Result<()> {
    let sender = connection.sender();
    for message in connection {
        sender.send(&message?)?;
    }
    Ok(())
}

fn echo_with_sender(tx: mpsc::Sender<Sender>) -> impl FnOnce(&mut Connection) -> io::Result<()> {
    move |connection| {
        tx.send(connection.sender()).unwrap();
        echo(connection)
    }
}

#[test]
fn upgrade_preserves_pipelined_frames_and_flushes_close_before_eof() {
    let mut client = Client::connect(&listen(), echo);
    let request = [REQUEST, HELLO, CLOSE].concat();

    client.send(&request);
    let headers = client.headers();
    let frames = client.until_eof();
    let finished = client.worker.join().unwrap();

    assert!(headers.starts_with("HTTP/1.1 101 "));
    assert!(headers.contains("Sec-WebSocket-Accept: s3pPLMBiTxaQ9kYGzzhZRbK+xOo=\r\n"));
    assert_eq!(frames, b"\x81\x05Hello\x88\x02\x03\xe8");
    finished.unwrap();
}

// RFC 6455 §§5.4, 5.5.2. Control frames can interrupt fragmented messages.
#[test]
fn ping_in_fragmented_text_produces_pong_before_the_complete_echo() {
    let mut client = Client::connect(&listen(), echo);
    client.upgrade();

    client.send(b"\x01\x82\0\0\0\0He\x89\x81\0\0\0\0?\x80\x83\0\0\0\0llo");
    let frames = client.read(10);

    assert_eq!(frames, b"\x8a\x01?\x81\x05Hello");
}

// RFC 6455 §5.2. This payload spans several socket reads.
#[test]
fn partial_binary_frame_is_retained_until_the_whole_payload_arrives() {
    let mut client = Client::connect(&listen(), echo);
    client.upgrade();
    let payload = (0..=255).cycle().take(32768).collect::<Vec<u8>>();

    client.send(b"\x82\xfe\x80\x00\0\0\0\0");
    for chunk in payload.chunks(301) {
        client.send(chunk);
    }
    let header = client.read(4);
    let echo = client.read(payload.len());

    assert_eq!(header, b"\x82\x7e\x80\x00");
    assert_eq!(echo, payload);
}

#[test]
fn server_can_push_to_each_idle_client_while_another_opening_handshake_is_incomplete() {
    let listener = listen();
    let mut pending_client = Client::connect(&listener, echo);
    pending_client.send(b"GET /");
    let (tx, rx) = mpsc::channel();
    let mut first = Client::connect(&listener, echo_with_sender(tx.clone()));
    first.upgrade();
    let to_first = rx.recv_timeout(TIMEOUT).unwrap();
    let mut second = Client::connect(&listener, echo_with_sender(tx));
    second.upgrade();
    let to_second = rx.recv_timeout(TIMEOUT).unwrap();

    to_second.send(&Message::Binary(vec![2])).unwrap();
    to_first.send(&Message::Text("1".into())).unwrap();
    let first_frame = first.read(3);
    let second_frame = second.read(3);

    assert_eq!(first_frame, b"\x81\x011");
    assert_eq!(second_frame, b"\x82\x01\x02");
}

#[test]
fn transport_loss_releases_worker_and_invalidates_retained_sender() {
    let (tx, rx) = mpsc::channel();
    let mut client = Client::connect(&listen(), echo_with_sender(tx));
    client.upgrade();
    let sender = rx.recv_timeout(TIMEOUT).unwrap();

    client.wire.get_mut().shutdown(Shutdown::Write).unwrap();
    let frames = client.until_eof();
    let finished = client.worker.join().unwrap();
    let send = sender.send(&Message::Binary(vec![1]));

    assert!(frames.is_empty());
    assert_eq!(finished.unwrap_err().kind(), io::ErrorKind::UnexpectedEof);
    assert_eq!(send.unwrap_err().kind(), io::ErrorKind::NotConnected);
}

// RFC 6455 §§5.1, 7.4.1. An unmasked client frame fails just this connection.
#[test]
fn protocol_error_sends_close_and_leaves_other_connections_usable() {
    let listener = listen();
    let mut bad = Client::connect(&listener, echo);
    bad.upgrade();
    let mut healthy = Client::connect(&listener, echo);
    healthy.upgrade();

    bad.send(b"\x81\x00");
    let close = bad.until_eof();
    let failed = bad.worker.join().unwrap();
    healthy.send(HELLO);
    let message = healthy.read(7);

    assert_eq!(close, b"\x88\x02\x03\xea");
    assert_eq!(failed.unwrap_err().kind(), io::ErrorKind::InvalidData);
    assert_eq!(message, b"\x81\x05Hello");
}

// RFC 6455 §4.4. Forward the engine's rejection before closing the transport.
#[test]
fn unsupported_version_flushes_http_rejection_without_starting_the_application() {
    let mut client = Client::connect(&listen(), |_| panic!("unexpected upgrade"));
    let request = str::from_utf8(REQUEST)
        .unwrap()
        .replace("Version: 13", "Version: 12");

    client.send(request.as_bytes());
    let reply = String::from_utf8(client.until_eof()).unwrap();
    let finished = client.worker.join().unwrap();

    assert!(reply.starts_with("HTTP/1.1 426 "));
    assert!(reply.contains("Sec-WebSocket-Version: 13\r\n"));
    assert_eq!(finished.unwrap_err().kind(), io::ErrorKind::InvalidData);
}

// RFC 6455 §§5.5.2, 7.1.2. The server still answers Ping while waiting for peer Close.
#[test]
fn returning_from_the_application_completes_a_server_initiated_close() {
    let mut client = Client::connect(&listen(), |_| Ok(()));
    client.upgrade();

    let close_frame = client.read(2);
    client.send(b"\x89\x81\0\0\0\0?");
    client.send(CLOSE);
    let final_reply = client.until_eof();
    let finished = client.worker.join().unwrap();

    assert_eq!(close_frame, b"\x88\x00");
    assert_eq!(final_reply, b"\x8a\x01?");
    finished.unwrap();
}

#[test]
fn missing_close_reply_releases_worker_and_socket_at_the_deadline() {
    let mut client = Client::connect(&listen(), |_| Ok(()));
    client.upgrade();

    let frames = client.until_eof();
    let error = client.worker.join().unwrap().unwrap_err();

    assert_eq!(frames, b"\x88\x00");
    assert!(matches!(
        error.kind(),
        io::ErrorKind::TimedOut | io::ErrorKind::WouldBlock
    ));
}

#[cfg(target_os = "linux")]
#[path = "network/reactor.rs"]
mod reactor;
