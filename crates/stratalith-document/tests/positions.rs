use stratalith_document::builder::{
    block, document, emphasis, inline, paragraph, strong, text, text_block,
};
use stratalith_document::{
    Affinity, Document, HeadingLevel, NodeId, PositionError, TextBlock, TextBlockPosition, kind,
};

type Local = (NodeId, usize);

// One row per block offset, with the upstream result followed by the downstream result.
fn check_positions(doc: &Document, block: NodeId, rows: &[(Local, Local)]) {
    let len = rows.len() - 1;
    assert_eq!(TextBlock::new(doc, block).unwrap().cursor_len(), len);
    for affinity in [Affinity::Upstream, Affinity::Downstream] {
        let at = |offset| TextBlockPosition {
            block,
            offset,
            affinity,
        };
        for (offset, &(up, down)) in rows.iter().enumerate() {
            let pos = at(offset);
            let expected = match affinity {
                Affinity::Upstream => up,
                Affinity::Downstream => down,
            };
            let local = pos.to_node_position(doc).unwrap();
            assert_eq!((local.node(), local.node_offset()), expected, "{pos:?}");

            let start = doc.offset_in_text_block(local.node()).unwrap();
            assert_eq!(start.block, block);
            assert_eq!(start.affinity, Affinity::Downstream);
            assert_eq!(start.offset + local.node_offset(), offset, "{pos:?}");
        }
        for invalid in [len + 1, usize::MAX] {
            assert!(matches!(
                at(invalid).to_node_position(doc),
                Err(PositionError::OffsetOutOfBounds { offset, len: width })
                    if offset == invalid && width == len
            ));
        }
    }
}

#[test]
fn nested_positions_skip_image_contents_and_recover_each_scalar_boundary() {
    let mut ids = [None; 9];
    let [leading, word, image, alt, soft, code, hard, html, last] = &mut ids;
    let picture = kind::Image {
        url: "/cat".into(),
        title: None,
    };
    let content = paragraph([
        text("").capture(leading),
        strong([
            text("猫🌱").capture(word),
            text(""),
            emphasis([
                inline(picture, [strong([text("hidden").capture(alt)])]).capture(image),
                inline(kind::SoftBreak, []).capture(soft),
                inline(kind::Code("e\u{301}".into()), []).capture(code),
            ]),
        ]),
        inline(kind::HardBreak, []).capture(hard),
        inline(kind::InlineHtml("<br>".into()), []).capture(html),
        text(""),
        inline(kind::Code(String::new()), []).capture(last),
        strong([]),
    ]);
    let doc = document([block(kind::BlockQuote, [content])]).unwrap();
    let para = doc.node(doc.blocks()[0]).unwrap().children()[0];
    let [leading, word, image, alt, soft, code, hard, html, last] =
        ids.map(Option::unwrap);

    check_positions(
        &doc,
        para,
        &[
            ((leading, 0), (word, 0)),
            ((word, 1), (word, 1)),
            ((word, 2), (image, 0)),
            ((image, 1), (soft, 0)),
            ((soft, 1), (code, 0)),
            ((code, 1), (code, 1)),
            ((code, 2), (hard, 0)),
            ((hard, 1), (html, 0)),
            ((html, 1), (last, 0)),
        ],
    );
    assert!(matches!(
        doc.offset_in_text_block(alt),
        Err(PositionError::NoCursorPosition(id)) if id == alt
    ));
}

#[test]
fn empty_containers_empty_leaves_and_code_blocks_resolve_distinctly() {
    let (mut first, mut last) = (None, None);
    let heading = kind::Heading {
        level: HeadingLevel::H4,
    };
    let code = |s: &str| {
        block(
            kind::CodeBlock {
                language: None,
                code: s.into(),
            },
            [],
        )
    };
    let doc = document([
        text_block(heading, [emphasis([])]),
        paragraph([
            text("").capture(&mut first),
            strong([text("").capture(&mut last)]),
        ]),
        code(""),
        code("β\r\n🌱"),
    ])
    .unwrap();
    let [heading, empty, blank_code, source] = *doc.blocks().first_chunk::<4>().unwrap();

    for block in [heading, blank_code] {
        check_positions(&doc, block, &[((block, 0), (block, 0))]);
    }
    check_positions(&doc, empty, &[((first.unwrap(), 0), (last.unwrap(), 0))]);
    let rows = [0, 1, 2, 3, 4].map(|i| ((source, i), (source, i)));
    check_positions(&doc, source, &rows);
}

#[test]
fn non_text_blocks_and_unissued_ids_are_rejected_before_offset_lookup() {
    let mut leaf = None;
    let doc = document([block(
        kind::BlockQuote,
        [paragraph([text("x").capture(&mut leaf)])],
    )])
    .unwrap();
    let missing = doc.unissued_node_ids().next().unwrap();
    for affinity in [Affinity::Upstream, Affinity::Downstream] {
        let at = |block| TextBlockPosition {
            block,
            offset: usize::MAX,
            affinity,
        };
        for block in [doc.blocks()[0], leaf.unwrap()] {
            assert!(matches!(
                at(block).to_node_position(&doc),
                Err(PositionError::NotTextBlock(id)) if id == block
            ));
        }
        assert!(matches!(
            at(missing).to_node_position(&doc),
            Err(PositionError::NodeNotFound(id)) if id == missing
        ));
    }
}
