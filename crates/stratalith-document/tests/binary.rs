use stratalith_codec::{Reader, Writer};
use stratalith_document::binary::{read_kind, write_kind};
use stratalith_document::{HeadingLevel, ListKind, NodeKind, kind};

fn check(kind: impl Into<NodeKind>, bytes: &[u8]) {
    let kind = kind.into();
    let mut writer = Writer::default();
    writer.write_bytes(b"op");
    write_kind(&mut writer, &kind);
    assert_eq!(
        writer.into_bytes(),
        [b"op".as_slice(), bytes].concat(),
        "{kind:?}"
    );

    // A following operation field must survive even when the last attribute is empty.
    let input = [bytes, &[0x78, 0x56, 0x34, 0x12]].concat();
    let mut reader = Reader::new(&input);
    assert_eq!(read_kind(&mut reader).unwrap(), kind);
    assert_eq!(reader.remaining(), 4);
    assert_eq!(reader.read_u32_le(), Some(0x1234_5678));
    for end in 0..bytes.len() {
        let mut short = Reader::new(&bytes[..end]);
        assert!(read_kind(&mut short).is_err(), "{kind:?} at byte {end}");
    }
}

#[test]
fn structural_tags_and_attributes_use_the_assigned_wire_values() {
    check(kind::Paragraph, &[0]);
    check(kind::BlockQuote, &[1]);
    let list = |kind, tight| kind::List { kind, tight };
    check(list(ListKind::Bullet, true), &[2, 1]);
    check(
        list(ListKind::Ordered { start: u32::MAX }, false),
        &[3, 255, 255, 255, 255, 0],
    );
    check(
        list(ListKind::Ordered { start: 0x1234_5678 }, true),
        &[3, 0x78, 0x56, 0x34, 0x12, 1],
    );
    check(kind::ListItem, &[4]);
    check(kind::ThematicBreak, &[5]);
    for (level, byte) in [
        (HeadingLevel::H1, 0),
        (HeadingLevel::H2, 1),
        (HeadingLevel::H3, 2),
        (HeadingLevel::H4, 3),
        (HeadingLevel::H5, 4),
        (HeadingLevel::H6, 5),
    ] {
        check(kind::Heading { level }, &[7, byte]);
    }
    check(kind::SoftBreak, &[11]);
    check(kind::HardBreak, &[12]);
    check(kind::Strong, &[14]);
    check(kind::Emphasis, &[15]);
}

#[test]
fn string_lengths_count_utf8_bytes_and_absence_differs_from_empty() {
    check(kind::BlockHtml(String::new()), &[6, 0, 0, 0, 0]);
    let code = |language| kind::CodeBlock {
        language,
        code: "β".into(),
    };
    check(code(None), &[8, 255, 255, 255, 255, 2, 0, 0, 0, 0xce, 0xb2]);
    check(
        code(Some(String::new())),
        &[8, 0, 0, 0, 0, 2, 0, 0, 0, 0xce, 0xb2],
    );
    check(
        kind::Text("🌱\0e\u{301}".into()),
        &[9, 8, 0, 0, 0, 0xf0, 0x9f, 0x8c, 0xb1, 0, b'e', 0xcc, 0x81],
    );
    check(kind::Code("a\r\n".into()), &[10, 3, 0, 0, 0, b'a', 13, 10]);
    check(
        kind::InlineHtml("猫".into()),
        &[13, 3, 0, 0, 0, 0xe7, 0x8c, 0xab],
    );
    let link = |title| kind::Link {
        url: "/".into(),
        title,
    };
    check(link(None), &[16, 1, 0, 0, 0, b'/', 255, 255, 255, 255]);
    check(link(Some(String::new())), &[16, 1, 0, 0, 0, b'/', 0, 0, 0, 0]);
    check(
        kind::Image {
            url: "x".into(),
            title: Some("猫".into()),
        },
        &[17, 1, 0, 0, 0, b'x', 3, 0, 0, 0, 0xe7, 0x8c, 0xab],
    );
}

#[test]
fn invalid_discriminants_and_malformed_fields_are_rejected() {
    let reject = |bytes: &[u8]| {
        assert!(read_kind(&mut Reader::new(bytes)).is_err(), "{bytes:?}");
    };
    reject(&[18]);
    reject(&[255]);
    reject(&[2, 2]);
    reject(&[3, 0, 0, 0, 0, 255]);
    reject(&[7, 6]);
    reject(&[7, 255]);
    for tag in [6, 9, 10, 13, 16, 17] {
        reject(&[tag, 255, 255, 255, 255, 0, 0, 0, 0]);
    }
    reject(&[8, 0, 0, 0, 0, 255, 255, 255, 255]);
    reject(&[9, 254, 255, 255, 255, b'x']);
    reject(&[9, 1, 0, 0, 0, 0xc3, 0xa9]);
    reject(&[8, 1, 0, 0, 0, 0xff, 0, 0, 0, 0]);
    reject(&[16, 0, 0, 0, 0, 3, 0, 0, 0, 0xed, 0xa0, 0x80]);
}
