#![cfg(any(target_os = "macos", target_os = "linux"))]

use std::io::{self, BufRead, BufReader, Read, Write};
use std::net::{SocketAddr, TcpListener, TcpStream};
use std::thread::{self, JoinHandle};
use std::time::Duration;
use stratalith_websocket::{OpeningHandshakeError, ServerOpeningHandshake};
use stratalith_websocket_client::{Connection, Limits, Message, OpeningHandshakeRequest, connect};

struct Server {
    addr: SocketAddr,
    worker: JoinHandle<()>,
}

impl Server {
    fn start(serve: impl FnOnce(TcpListener) + Send + 'static) -> Self {
        let listener = TcpListener::bind(("127.0.0.1", 0)).unwrap();
        Self {
            addr: listener.local_addr().unwrap(),
            worker: thread::spawn(move || serve(listener)),
        }
    }

    fn wire(serve: impl FnOnce(TcpStream, Vec<u8>) + Send + 'static) -> Self {
        Self::start(move |listener| {
            let (socket, _) = listener.accept().unwrap();
            let timeout = Some(Duration::from_secs(10));
            socket.set_read_timeout(timeout).unwrap();
            socket.set_write_timeout(timeout).unwrap();
            let mut reader = BufReader::new(&socket);
            let mut request = Vec::new();
            while reader.read_until(b'\n', &mut request).unwrap() > 2 {}
            serve(socket, request);
        })
    }

    fn connect(&self) -> io::Result<Connection> {
        let request = OpeningHandshakeRequest::new("example.test", "/chat?room=1").unwrap();
        connect(self.addr, request, Limits::default())
    }
}

fn upgrade(socket: &mut TcpStream, request: &[u8], first_frames: &[u8]) {
    let mut response = Vec::new();
    let opening = ServerOpeningHandshake::read(&mut &request[..], Limits::default(), &mut response)
        .unwrap()
        .unwrap();
    assert_eq!(opening.request().host(), "example.test");
    assert_eq!(opening.request().resource_name(), "/chat?room=1");
    opening.accept(&[], &mut response);
    response.extend_from_slice(first_frames);
    socket.write_all(&response).unwrap();
}

// RFC 6455 §§5.2–5.3. Verify the masked bytes of a short client control frame.
fn expect_control(socket: &mut TcpStream, opcode: u8, expected: &[u8]) {
    let mut header_and_mask = [0; 6];
    socket.read_exact(&mut header_and_mask).unwrap();
    assert_eq!(
        header_and_mask[..2],
        [0x80 | opcode, 0x80 | expected.len() as u8]
    );
    let mut payload = vec![0; expected.len()];
    socket.read_exact(&mut payload).unwrap();
    for (i, byte) in payload.iter_mut().enumerate() {
        *byte ^= header_and_mask[2 + i % 4];
    }
    assert_eq!(payload, expected);
}

#[test]
fn server_push_and_client_binary_echo_work_over_the_same_connection() {
    let server = Server::start(|listener| {
        stratalith_websocket_server::accept(&listener, Limits::default(), |peer| {
            let sender = peer.sender();
            sender.send(&Message::Text("ready".into()))?;
            for message in peer {
                sender.send(&message?)?;
            }
            Ok(())
        })
        .unwrap()
        .join()
        .unwrap()
        .unwrap();
    });
    let mut client = server.connect().unwrap();
    let sender = client.sender();
    let bytes: Vec<u8> = (0..=255).cycle().take(32817).collect();
    let binary = Message::Binary(bytes.clone());

    let ready = client.next().unwrap().unwrap();
    let writer = thread::spawn(move || sender.send(&binary).unwrap());
    let echo = client.next().unwrap().unwrap();
    client.close().unwrap();
    writer.join().unwrap();
    server.worker.join().unwrap();

    assert_eq!(ready, Message::Text("ready".into()));
    assert_eq!(echo, Message::Binary(bytes));
}

// RFC 6455 §§5.4, 5.5.2. A control frame may arrive inside a fragmented message.
#[test]
fn pipelined_ping_and_fragments_survive_the_upgrade_and_peer_close_is_answered() {
    let server = Server::wire(|mut socket, request| {
        upgrade(&mut socket, &request, b"\x01\x02He\x89\x01?");
        expect_control(&mut socket, 10, b"?");
        socket.write_all(b"\x80\x03llo\x88\x02\x03\xe8").unwrap();
        expect_control(&mut socket, 8, &1000u16.to_be_bytes());
    });
    let mut client = server.connect().unwrap();
    let sender = client.sender();

    let message = client.next().unwrap().unwrap();
    let end = client.next();
    let send = sender.send(&Message::Binary(vec![]));
    server.worker.join().unwrap();

    assert_eq!(message, Message::Text("Hello".into()));
    assert!(end.is_none());
    assert_eq!(send.unwrap_err().kind(), io::ErrorKind::NotConnected);
}

#[test]
fn rejected_upgrade_preserves_the_http_status() {
    let server = Server::wire(|mut socket, _| {
        socket
            .write_all(b"HTTP/1.1 403 Forbidden\r\nContent-Length: 0\r\n\r\n")
            .unwrap();
    });

    let error = server.connect().err().unwrap();
    server.worker.join().unwrap();

    assert_eq!(error.kind(), io::ErrorKind::InvalidData);
    assert_eq!(
        error
            .get_ref()
            .unwrap()
            .downcast_ref::<OpeningHandshakeError>(),
        Some(&OpeningHandshakeError::HttpStatus(403))
    );
}

#[test]
fn eof_during_a_partial_message_yields_one_error_and_disables_sending() {
    let server = Server::wire(|mut socket, request| {
        upgrade(&mut socket, &request, b"\x82\x05xy");
    });
    let mut client = server.connect().unwrap();
    let sender = client.sender();

    let error = client.next().unwrap().unwrap_err();
    let end = client.next();
    let send = sender.send(&Message::Binary(vec![]));
    server.worker.join().unwrap();

    assert_eq!(error.kind(), io::ErrorKind::UnexpectedEof);
    assert!(end.is_none());
    assert_eq!(send.unwrap_err().kind(), io::ErrorKind::NotConnected);
}

#[test]
fn eof_after_local_close_without_a_peer_close_is_abnormal() {
    let server = Server::wire(|mut socket, request| {
        upgrade(&mut socket, &request, &[]);
        expect_control(&mut socket, 8, &[]);
    });
    let client = server.connect().unwrap();

    let error = client.close().unwrap_err();
    server.worker.join().unwrap();

    assert_eq!(error.kind(), io::ErrorKind::UnexpectedEof);
}

#[test]
fn invalid_server_frame_flushes_protocol_close_before_reporting_failure() {
    let server = Server::wire(|mut socket, request| {
        upgrade(&mut socket, &request, b"\x82\x80\0\0\0\0");
        expect_control(&mut socket, 8, &1002u16.to_be_bytes());
    });
    let mut client = server.connect().unwrap();

    let error = client.next().unwrap().unwrap_err();
    server.worker.join().unwrap();

    assert_eq!(error.kind(), io::ErrorKind::InvalidData);
}
