use stratalith_websocket::*;

use super::{SAMPLE_MASKING_KEY, client, server};

// RFC 6455 §§5.2, 5.3, 5.7: the two independently specified "Hello" frames.
#[test]
fn both_roles_emit_the_rfc_wire_examples() {
    let message = Message::Text("Hello".into());
    let mut client = client(|| SAMPLE_MASKING_KEY, Limits::default());
    let mut server = server(Limits::default());
    let mut masked = Vec::new();
    let mut unmasked = Vec::new();

    client.send_message(&message, &mut masked);
    server.send_message(&message, &mut unmasked);

    assert_eq!(
        masked,
        [
            0x81, 0x85, 0x37, 0xfa, 0x21, 0x3d, 0x7f, 0x9f, 0x4d, 0x51, 0x58
        ]
    );
    assert_eq!(unmasked, b"\x81\x05Hello");
}

// RFC 6455 §§5.2, 5.7: the endpoints exchange messages across both length boundaries.
#[test]
fn binary_messages_round_trip_at_each_payload_length_boundary() {
    for size in [0, 125, 126, 65535, 65536] {
        let mut server = server(Limits::default());
        let client = client(|| SAMPLE_MASKING_KEY, Limits::default());
        let message = Message::Binary(vec![0xa5; size]);
        let mut wire = Vec::new();

        server.send_message(&message, &mut wire);
        let mut input = wire.as_slice();
        let ReceiveProgress::Event { event, .. } =
            client.receive(&mut input, &mut Vec::new()).unwrap()
        else {
            panic!("complete frame of {size} bytes")
        };

        assert_eq!(event, Event::Message(message));
        assert!(input.is_empty());
    }
}

// RFC 6455 §§5.2–5.3: the input cursor retains a partial header, key or payload.
#[test]
fn masked_frame_survives_every_partial_read_boundary() {
    let mut server = server(Limits::default());
    let mut wire = Vec::new();
    client(|| SAMPLE_MASKING_KEY, Limits::default())
        .send_message(&Message::Binary(vec![0xff; 126]), &mut wire);
    for end in 0..wire.len() {
        let prefix = &wire[..end];
        let mut input = prefix;
        let mut output = Vec::new();

        let progress = server.receive(&mut input, &mut output).unwrap();

        let ReceiveProgress::Incomplete(next) = progress else {
            panic!("premature frame at {end}")
        };
        assert_eq!(input, prefix);
        assert!(output.is_empty());
        server = next;
    }
    let mut input = wire.as_slice();

    let ReceiveProgress::Event { event, .. } = server.receive(&mut input, &mut Vec::new()).unwrap()
    else {
        panic!("complete frame")
    };

    assert!(input.is_empty());
    assert_eq!(event, Event::Message(Message::Binary(vec![0xff; 126])));
}

// RFC 6455 §§5.3–5.5.3: each fragment and automatic control reply draws a new key.
#[test]
fn every_client_frame_draws_a_key_including_empty_control_frames() {
    let mut n = 0;
    let mut client = client(
        move || {
            n += 1;
            [n; 4]
        },
        Limits::default(),
    );
    let mut wire = Vec::new();

    client.send_fragmented(
        &Message::Binary(vec![0, 0, 0]),
        1.try_into().unwrap(),
        &mut wire,
    );
    client.send_ping(&[], &mut wire).unwrap();
    let ReceiveProgress::Event {
        endpoint: client, ..
    } = client
        .receive(&mut b"\x89\x00".as_slice(), &mut wire)
        .unwrap()
    else {
        panic!("Ping")
    };
    let _ = client.close(None, &mut wire).unwrap();

    assert_eq!(
        wire,
        [
            0x02, 0x81, 1, 1, 1, 1, 1, 0x00, 0x81, 2, 2, 2, 2, 2, 0x80, 0x81, 3, 3, 3, 3, 3, 0x89,
            0x80, 4, 4, 4, 4, 0x8a, 0x80, 5, 5, 5, 5, 0x88, 0x80, 6, 6, 6, 6,
        ]
    );
}

// RFC 6455 §§5.4–5.6, 8.1: controls may interrupt a UTF-8 sequence. The
// receiver retains the fragmented text until the final continuation arrives.
#[test]
fn ping_and_pong_between_text_fragments_preserve_the_message() {
    let client = client(|| [0; 4], Limits::default());
    let mut first = b"\x01\x01\xf0\x89\x02hi\x8a\x02ok\x00\x01\x9f\x80\x02\x98".as_slice();
    let mut output = Vec::new();

    let ReceiveProgress::Event {
        endpoint: client,
        event: ping,
    } = client.receive(&mut first, &mut output).unwrap()
    else {
        panic!("Ping")
    };
    let ReceiveProgress::Event {
        endpoint: client,
        event: pong,
    } = client.receive(&mut first, &mut output).unwrap()
    else {
        panic!("Pong")
    };
    let ReceiveProgress::Incomplete(client) = client.receive(&mut first, &mut output).unwrap()
    else {
        panic!("partial continuation")
    };
    let mut rest = first.to_vec();
    rest.push(0x80);
    let ReceiveProgress::Event { event, .. } =
        client.receive(&mut rest.as_slice(), &mut output).unwrap()
    else {
        panic!("text message")
    };

    assert_eq!(first, b"\x80\x02\x98");
    assert_eq!(ping, Event::Ping(b"hi".to_vec()));
    assert_eq!(pong, Event::Pong(b"ok".to_vec()));
    assert_eq!(output, b"\x8a\x82\0\0\0\0hi");
    assert_eq!(event, Event::Message(Message::Text("😀".into())));
}

// RFC 6455 §§5.1–5.6, 7.1.7, 7.4, 8.1: fail the connection, emit a single
// role-correct Close, and never expose a usable endpoint on peer errors.
#[test]
fn malformed_frames_fail_the_client_with_the_appropriate_close_code() {
    let cases: &[(&[u8], ProtocolError, u16)] = &[
        (b"\xc1\0", ProtocolError::ReservedBits, 1002),
        (b"\xa1\0", ProtocolError::ReservedBits, 1002),
        (b"\x91\0", ProtocolError::ReservedBits, 1002),
        (b"\x83\0", ProtocolError::ReservedOpcode, 1002),
        (b"\x8b\0", ProtocolError::ReservedOpcode, 1002),
        (b"\x89\x80", ProtocolError::IncorrectMask, 1002),
        (b"\x09\0", ProtocolError::FragmentedControlFrame, 1002),
        (b"\x8a\x7e", ProtocolError::ControlFrameTooLarge, 1002),
        (b"\x82\x7e\0\x7d", ProtocolError::InvalidPayloadLength, 1002),
        (
            b"\x82\x7f\0\0\0\0\0\0\xff\xff",
            ProtocolError::InvalidPayloadLength,
            1002,
        ),
        (
            b"\x82\x7f\x80\0\0\0\0\0\0\0",
            ProtocolError::InvalidPayloadLength,
            1002,
        ),
        (b"\x80\0", ProtocolError::UnexpectedContinuation, 1002),
        (b"\x02\0\x81\0", ProtocolError::ExpectedContinuation, 1002),
        (b"\x81\x02\xc0\x80", ProtocolError::InvalidUtf8, 1007),
        (b"\x01\x01\xff", ProtocolError::InvalidUtf8, 1007),
        (b"\x01\x01\xe2\x80\0", ProtocolError::InvalidUtf8, 1007),
        (b"\x88\x01\x01", ProtocolError::InvalidClosePayload, 1002),
        (b"\x88\x02\x03\xed", ProtocolError::InvalidCloseCode, 1002),
        (
            b"\x88\x03\x03\xed\xff",
            ProtocolError::InvalidCloseCode,
            1002,
        ),
        (b"\x88\x03\x03\xe8\xff", ProtocolError::InvalidUtf8, 1007),
        (
            b"\x82\x7f\x40\0\0\0\0\0\0\0",
            ProtocolError::MessageTooBig,
            1009,
        ),
    ];
    for (wire, error, code) in cases {
        let client = client(|| [0; 4], Limits::default());
        let mut input = *wire;
        let mut output = Vec::new();

        let result = client.receive(&mut input, &mut output);

        assert_eq!(result.err().as_ref(), Some(error), "{wire:?}");
        assert_eq!(&output[..6], &[0x88, 0x82, 0, 0, 0, 0]);
        assert_eq!(&output[6..], &code.to_be_bytes());
    }
}

// RFC 6455 §§5.1, 5.3: clients mask data and control frames even with no payload.
#[test]
fn server_rejects_unmasked_client_frames() {
    for opcode in [0x81, 0x82, 0x89, 0x8a, 0x88] {
        let server = server(Limits::default());
        let wire = [opcode, 0];
        let mut output = Vec::new();

        let result = server.receive(&mut wire.as_slice(), &mut output);

        assert_eq!(result.err(), Some(ProtocolError::IncorrectMask));
        assert_eq!(output, b"\x88\x02\x03\xea");
    }
}

// RFC 6455 §10.4: enforce cumulative size as soon as the next header is complete.
#[test]
fn fragmented_message_limit_is_checked_before_the_continuation_payload_arrives() {
    let client = client(
        || [0; 4],
        Limits {
            max_message_size: 3,
            ..Limits::default()
        },
    );
    let mut input = b"\x02\x02ab\x80\x02".as_slice();
    let mut output = Vec::new();

    let result = client.receive(&mut input, &mut output);

    assert_eq!(result.err(), Some(ProtocolError::MessageTooBig));
    assert_eq!(output, b"\x88\x82\0\0\0\0\x03\xf1");
}

// RFC 6455 §§5.5.2–5.5.3, 10.4: control payloads have their own 125-byte limit.
#[test]
fn ping_at_the_control_limit_can_interrupt_a_full_size_message() {
    let client = client(
        || [0; 4],
        Limits {
            max_message_size: 1,
            ..Limits::default()
        },
    );
    let mut frames = b"\x02\x01x\x89\x7d".to_vec();
    frames.extend_from_slice(&[0xab; 125]);
    frames.extend_from_slice(b"\x80\0");
    let mut input = frames.as_slice();
    let mut output = Vec::new();

    let ReceiveProgress::Event {
        endpoint: client,
        event: ping,
    } = client.receive(&mut input, &mut output).unwrap()
    else {
        panic!("Ping")
    };
    let ReceiveProgress::Event { event, .. } = client.receive(&mut input, &mut output).unwrap()
    else {
        panic!("message at limit")
    };

    assert_eq!(ping, Event::Ping(vec![0xab; 125]));
    assert_eq!(event, Event::Message(Message::Binary(vec![b'x'])));
    assert_eq!(output.len(), 131);
    assert_eq!(&output[6..], &[0xab; 125]);
}
