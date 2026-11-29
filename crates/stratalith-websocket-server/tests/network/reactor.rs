use super::{CLOSE, HELLO, REQUEST, TIMEOUT, listen};
use std::io::{BufRead, BufReader, Read, Write};
use std::net::{SocketAddr, TcpStream};
use std::thread::{self, JoinHandle};
use stratalith_websocket_server::{
    Limits, Message,
    reactor::{Event, Reactor},
};

struct Host {
    addr: SocketAddr,
    worker: JoinHandle<()>,
}

impl Host {
    fn start(limit: usize, serve: impl FnOnce(Reactor) + Send + 'static) -> Self {
        let listener = listen();
        let addr = listener.local_addr().unwrap();
        let reactor = Reactor::new(listener, Limits::default(), limit).unwrap();
        Self {
            addr,
            worker: thread::spawn(move || serve(reactor)),
        }
    }

    fn connect(&self) -> BufReader<TcpStream> {
        let stream = TcpStream::connect(self.addr).unwrap();
        stream.set_read_timeout(Some(TIMEOUT)).unwrap();
        stream.set_write_timeout(Some(TIMEOUT)).unwrap();
        BufReader::new(stream)
    }
}

fn headers(wire: &mut BufReader<TcpStream>) -> String {
    let mut headers = String::new();
    while wire.read_line(&mut headers).unwrap() > 2 {}
    headers
}

fn upgrade(host: &Host) -> BufReader<TcpStream> {
    let mut wire = host.connect();
    wire.get_mut().write_all(REQUEST).unwrap();
    assert!(headers(&mut wire).starts_with("HTTP/1.1 101 "));
    wire
}

fn echo_one_peer(mut server: Reactor) {
    loop {
        match server.next_event().unwrap() {
            Event::Opened(_) => {}
            Event::Message(id, message) => server.send(id, &message).unwrap(),
            Event::Disconnected(_) => return,
        }
    }
}

// RFC 6455 §§4.2, 5.4–5.5. Mix split and coalesced input, then flush
// a frame spanning several write quanta before the peer's Close reply.
#[test]
fn pipelined_fragmented_and_large_frames_keep_wire_order_through_close() {
    let host = Host::start(1024 * 1024, echo_one_peer);
    let mut client = host.connect();
    let payload: Vec<u8> = (0..=255).cycle().take(192 * 1024).collect();
    let length = (payload.len() as u64).to_be_bytes();
    let fragmented = b"\x01\x82\0\0\0\0He\x89\x81\0\0\0\0?\x80\x83\0\0\0\0llo";
    let mut input = [REQUEST, fragmented, b"\x82\xff", &length, &[0; 4]].concat();
    input.extend_from_slice(&payload);
    input.extend_from_slice(CLOSE);

    for chunk in input.chunks(317) {
        client.get_mut().write_all(chunk).unwrap();
    }
    let response = headers(&mut client);
    let mut frames = Vec::new();
    client.read_to_end(&mut frames).unwrap();
    host.worker.join().unwrap();

    assert!(response.starts_with("HTTP/1.1 101 "));
    assert_eq!(
        frames,
        [
            b"\x8a\x01?\x81\x05Hello\x82\x7f".as_slice(),
            &length,
            &payload,
            b"\x88\x02\x03\xe8"
        ]
        .concat()
    );
}

#[test]
fn stalled_recipient_is_evicted_while_healthy_peer_keeps_exchanging_messages() {
    let host = Host::start(256 * 1024, |mut server| {
        let Event::Opened(slow) = server.next_event().unwrap() else {
            panic!("slow peer")
        };
        let Event::Opened(healthy) = server.next_event().unwrap() else {
            panic!("healthy peer")
        };
        let block = Message::Binary(vec![7; 64 * 1024]);
        let mut removed = Vec::new();
        while removed.len() < 2 {
            match server.next_event().unwrap() {
                Event::Message(peer, message) => {
                    assert_eq!(peer, healthy);
                    match server.send(slow, &block) {
                        Ok(()) => server.send(healthy, &message).unwrap(),
                        Err(error) if error.kind() == std::io::ErrorKind::WouldBlock => server
                            .send(healthy, &Message::Text("done!".into()))
                            .unwrap(),
                        Err(error) => panic!("{error}"),
                    }
                }
                Event::Disconnected(peer) => removed.push(peer),
                Event::Opened(_) => panic!("extra peer"),
            }
        }
        assert!(removed.contains(&healthy) && removed.contains(&slow));
    });
    let slow = upgrade(&host);
    let mut healthy = upgrade(&host);
    let mut replies = Vec::new();

    for _ in 0..1024 {
        healthy.get_mut().write_all(HELLO).unwrap();
        let mut reply = [0; 7];
        healthy.read_exact(&mut reply).unwrap();
        replies.push(reply);
        match &reply {
            b"\x81\x05done!" => break,
            b"\x81\x05Hello" => {}
            _ => panic!("unexpected echo"),
        }
    }
    healthy.get_mut().write_all(CLOSE).unwrap();
    let mut close = Vec::new();
    healthy.read_to_end(&mut close).unwrap();
    drop(slow);
    host.worker.join().unwrap();

    assert_eq!(replies.first(), Some(b"\x81\x05Hello"));
    assert_eq!(replies.last(), Some(b"\x81\x05done!"));
    assert_eq!(close, b"\x88\x02\x03\xe8");
}

#[test]
fn overflow_drains_the_preceding_frame_so_a_subscriber_can_resume_after_it() {
    const PAYLOAD: usize = 192 * 1024;
    let host = Host::start(PAYLOAD + 10, |mut server| {
        let Event::Opened(id) = server.next_event().unwrap() else {
            panic!("upgrade")
        };
        let message = Message::Binary(vec![7; PAYLOAD]);
        server.send(id, &message).unwrap();

        let overflow = server.send(id, &message);
        let end = server.next_event().unwrap();

        assert_eq!(overflow.unwrap_err().kind(), std::io::ErrorKind::WouldBlock);
        assert!(matches!(end, Event::Disconnected(peer) if peer == id));
    });
    let mut client = upgrade(&host);
    let mut bytes = Vec::new();

    client.read_to_end(&mut bytes).unwrap();
    host.worker.join().unwrap();

    assert_eq!(&bytes[..2], b"\x82\x7f");
    assert_eq!(&bytes[2..10], &(PAYLOAD as u64).to_be_bytes());
    assert_eq!(bytes[10..], vec![7; PAYLOAD]);
}

#[test]
fn server_close_answers_ping_until_peer_finishes_handshake() {
    let host = Host::start(1024, |mut server| {
        let Event::Opened(id) = server.next_event().unwrap() else {
            panic!("upgrade")
        };
        server.close(id).unwrap();
        assert!(matches!(server.next_event().unwrap(), Event::Disconnected(peer) if id == peer));
    });
    let mut client = upgrade(&host);

    let mut close = [0; 2];
    client.read_exact(&mut close).unwrap();
    client.get_mut().write_all(b"\x89\x81\0\0\0\0?").unwrap();
    client.get_mut().write_all(CLOSE).unwrap();
    let mut final_reply = Vec::new();
    client.read_to_end(&mut final_reply).unwrap();
    host.worker.join().unwrap();

    assert_eq!(close, *b"\x88\0");
    assert_eq!(final_reply, b"\x8a\x01?");
}

#[test]
fn rejected_frames_flush_a_protocol_close_without_disrupting_another_peer() {
    let host = Host::start(1024, |mut server| {
        let mut closed = 0;
        while closed < 3 {
            match server.next_event().unwrap() {
                Event::Message(id, message) => server.send(id, &message).unwrap(),
                Event::Disconnected(_) => closed += 1,
                Event::Opened(_) => {}
            }
        }
    });
    let mut opening = host.connect();
    opening.get_mut().write_all(b"GET /").unwrap();
    let mut bad = upgrade(&host);
    let mut good = upgrade(&host);

    bad.get_mut().write_all(b"\x81\x00").unwrap();
    let mut rejection = Vec::new();
    bad.read_to_end(&mut rejection).unwrap();
    drop(opening);
    good.get_mut().write_all(&[HELLO, CLOSE].concat()).unwrap();
    let mut echo = Vec::new();
    good.read_to_end(&mut echo).unwrap();
    host.worker.join().unwrap();

    assert_eq!(rejection, b"\x88\x02\x03\xea");
    assert_eq!(echo, b"\x81\x05Hello\x88\x02\x03\xe8");
}

#[test]
fn an_idle_peer_missing_its_close_reply_is_released_at_the_deadline() {
    let host = Host::start(1024, |mut server| {
        let Event::Opened(id) = server.next_event().unwrap() else {
            panic!("expected upgrade");
        };
        let start = std::time::Instant::now();
        server.close(id).unwrap();
        let disconnected = server.next_event().unwrap();

        assert!(matches!(disconnected, Event::Disconnected(peer) if peer == id));
        assert!(start.elapsed() >= std::time::Duration::from_secs(5));
    });
    let mut client = upgrade(&host);

    let mut reply = Vec::new();
    client.read_to_end(&mut reply).unwrap();
    host.worker.join().unwrap();

    assert_eq!(reply, b"\x88\0");
}
