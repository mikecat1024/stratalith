use super::tables::Tables;
use stratalith_document::{Affinity, BlockSpan, NodeKind, TextBlockPosition, binary};
use stratalith_markdown::{Markdown, MarkdownError, plugins::CommonMark};

fn tables() -> Markdown<'static> {
    Markdown::builder()
        .plugin(CommonMark)
        .block(Tables)
        .build()
        .unwrap()
}

// Cases adapted from the GFM table spec and cmark-gfm's test/extensions.txt.
#[test]
fn table_conversion_preserves_structure_after_normalizing_markers_and_rows() {
    for (input, expected) in [
        (
            "abc | def\n:- | -:\nxyz | ghi\nz\nx | y | dropped",
            "| abc | def |\n| :--- | ---: |\n| xyz | ghi |\n| z |  |\n| x | y |\n",
        ),
        (
            "123\n456\n| a | b |\n| ---| --- |\nd | e",
            "123\n456\n\n| a | b |\n| --- | --- |\n| d | e |\n",
        ),
        (
            "| a | **b** |\n| :-: | -- |\n| f\\|oo | `b\\|az` |",
            "| a | **b** |\n| :---: | --- |\n| f\\|oo | `b\\|az` |\n",
        ),
        (
            "> | a |\n> --- |\n> b\n\n- | a |\n  | --- |\n  | b |",
            "> | a |\n> | --- |\n> | b |\n\n- | a |\n  | --- |\n  | b |\n",
        ),
        (
            "| [a][ref] |\n|-|\n\n[ref]: /book",
            "| [a](</book>) |\n| --- |\n",
        ),
        (
            "| a | b |\n|-|-|\n> after",
            "| a | b |\n| --- | --- |\n\n> after\n",
        ),
    ] {
        let doc = tables().parse(input).unwrap();

        let decoded = binary::decode(&binary::encode(&doc)).unwrap();
        let output = tables().serialize(&decoded).unwrap();

        assert_eq!(output, expected, "input: {input}");
    }
}

#[test]
fn malformed_tables_and_fenced_code_keep_commonmark_meaning() {
    let inputs = ["| a | b |\n| - |", "~~~md\n| a |\n| - |\n~~~"];

    for source in inputs {
        let doc = tables().parse(source).unwrap();

        assert!(
            !doc.walk()
                .any(|node| matches!(node.kind(), NodeKind::ExtensionBlock(_)))
        );
    }
}

#[test]
fn plain_commonmark_paragraph_can_be_saved_in_the_table_dialect() {
    let doc = stratalith_markdown::parse("| a |\n| - |").unwrap();

    let output = tables().serialize(&doc).unwrap();

    assert_eq!(output, "| a |\n\\| - |\n");
}

#[test]
fn writing_a_table_without_its_codec_reports_the_extension_id() {
    let table = tables().parse("|a|\n|-|").unwrap();

    let error = stratalith_markdown::serialize(&table).unwrap_err();

    assert!(matches!(error, MarkdownError::MissingExtension(id) if id == "gfm.table"));
}

#[test]
fn a_custom_block_and_a_gfm_table_share_the_same_codec_registry() {
    let options = Markdown::builder()
        .plugin(CommonMark)
        .block(super::callouts::Callouts)
        .block(Tables)
        .build()
        .unwrap();
    let source = ":::note\nRead **this**.\n:::\n\n| a |\n| --- |\n";

    let doc = options.parse(source).unwrap();
    let output = options.serialize(&doc).unwrap();

    assert!(matches!(doc.node(doc.blocks()[0]).unwrap().kind(),
        NodeKind::ExtensionBlock(block) if block.id == "example.callout"));
    assert!(matches!(doc.node(doc.blocks()[1]).unwrap().kind(),
        NodeKind::ExtensionBlock(block) if block.id == "gfm.table"));
    assert_eq!(output, source);
}

#[test]
fn callout_preserves_preceding_text_nested_blocks_and_following_sibling() {
    let md = Markdown::builder()
        .plugin(CommonMark)
        .block(super::callouts::Callouts)
        .block(Tables)
        .build()
        .unwrap();
    let source =
        "before\n:::warning\nRead **this**.\n\n- first\n  - nested\n\n| x |\n| --- |\n:::\nafter";

    let doc = md.parse(source).unwrap();
    let output = md.serialize(&doc).unwrap();

    assert_eq!(doc.blocks().len(), 3);
    assert_eq!(
        output,
        "before\n\n:::warning\nRead **this**.\n\n- first\n  - nested\n\n| x |\n| --- |\n:::\n\nafter\n"
    );
}

#[test]
fn partial_table_rows_copy_as_tab_separated_text() {
    let md = tables();
    let doc = md.parse("|a|b|c|\n|-|-|-|\n|x|y|z|").unwrap();
    let cells: Vec<_> = doc
        .walk()
        .filter(|node| matches!(node.kind(), NodeKind::Paragraph(_)))
        .map(|node| node.id())
        .collect();
    let at = |i: usize, offset| TextBlockPosition {
        block: cells[i],
        offset,
        affinity: Affinity::Downstream,
    };

    let text = md
        .serialize_selection(&doc, BlockSpan::new(at(4, 1), at(1, 0)))
        .unwrap();

    assert_eq!(text, "b\tc\nx\ty");
}

#[test]
fn web_objects_round_trip_through_nested_markdown_and_snapshots() {
    let md = super::dialect();
    for source in [
        "See **[[記事]]** and $E=mc^2$.\n",
        ":::warning\n:::note\n[[Help]]\n:::\n:::\n",
        "$$\n  a + b\n\nc\n$$\n",
        "```mermaid\nflowchart TD\nA --> B\n```\n",
    ] {
        let doc = md.parse(source).unwrap();

        let restored = binary::decode(&binary::encode(&doc)).unwrap();
        let saved = md.serialize(&restored).unwrap();

        assert_eq!(saved, source);
    }
}

#[test]
fn code_and_escaped_markers_stay_literal() {
    let md = super::dialect();
    let source = r"\$x$ and `[[wiki]]` and \[[literal]]";

    let doc = md.parse(source).unwrap();
    let saved = md.serialize(&doc).unwrap();

    assert!(
        !doc.walk()
            .any(|n| matches!(n.kind(), NodeKind::ExtensionInline(_)))
    );
    assert!(saved.starts_with(r"\$x$"));
}

#[test]
fn registered_rule_order_decides_whether_mermaid_is_a_code_block() {
    let late = Markdown::builder()
        .plugin(CommonMark)
        .block(super::objects::MERMAID)
        .build()
        .unwrap();
    let source = "```mermaid\nA --> B\n```";

    let code = late.parse(source).unwrap();
    let diagram = super::dialect().parse(source).unwrap();

    assert!(matches!(
        code.walk().next().unwrap().kind(),
        NodeKind::CodeBlock(_)
    ));
    assert!(matches!(
        diagram.walk().next().unwrap().kind(),
        NodeKind::ExtensionBlock(_)
    ));
}

#[test]
fn disabled_syntax_remains_literal_when_exported() {
    use stratalith_markdown::commonmark;
    let md = Markdown::from_rules(&[&commonmark::AtxHeading], &[&commonmark::CodeSpan]).unwrap();
    let source = "# `code` and *literal*\n\n> text\n";

    let doc = md.parse(source).unwrap();
    let output = md.serialize(&doc).unwrap();

    assert_eq!(output, source);
    assert!(matches!(
        doc.walk().next().unwrap().kind(),
        NodeKind::Heading(_)
    ));
    assert!(
        !doc.walk()
            .any(|node| matches!(node.kind(), NodeKind::Emphasis(_) | NodeKind::BlockQuote(_)))
    );
}

#[test]
fn native_heading_syntax_can_be_replaced_and_written_by_an_application() {
    use stratalith_document::HeadingLevel;
    use stratalith_markdown::{BlockExtension, COMMONMARK_INLINES, ExtensionStart};
    struct Title;
    impl BlockExtension for Title {
        fn id(&self) -> &'static str {
            "example.title"
        }
        fn start(&self, _previous: Option<&str>, line: &str) -> Option<ExtensionStart> {
            Some(ExtensionStart::Emit(stratalith_markdown::Block::Heading(
                HeadingLevel::H1,
                line.strip_prefix("title: ")?.into(),
            )))
        }
        fn heading_marker(&self, level: HeadingLevel) -> Option<String> {
            (level == HeadingLevel::H1).then(|| "title:".into())
        }
    }
    let md = Markdown::from_rules(&[&Title], COMMONMARK_INLINES).unwrap();
    let source = "title: **Hello**\n\n# Literal\n";

    let doc = md.parse(source).unwrap();
    let saved = md.serialize(&doc).unwrap();

    assert!(matches!(
        doc.walk().next().unwrap().kind(),
        NodeKind::Heading(_)
    ));
    assert!(matches!(
        doc.node(doc.blocks()[1]).unwrap().kind(),
        NodeKind::Paragraph(_)
    ));
    assert_eq!(saved, "title: **Hello**\n\n\\# Literal\n");
}

#[test]
fn inline_priority_preserves_normal_links_and_shortcuts() {
    let normal = Markdown::builder()
        .plugin(CommonMark)
        .inline(super::objects::WIKI)
        .build()
        .unwrap();

    let literal = normal.parse("[[Help]]").unwrap();
    let custom = super::dialect().parse("[[Help]] and [Home](/)").unwrap();

    assert!(
        !literal
            .walk()
            .any(|n| matches!(n.kind(), NodeKind::ExtensionInline(_)))
    );
    assert!(
        custom
            .walk()
            .any(|n| matches!(n.kind(), NodeKind::ExtensionInline(_)))
    );
    assert!(custom.walk().any(|n| matches!(n.kind(), NodeKind::Link(_))));
}

#[test]
fn table_edits_keep_markdown_structure_and_undo_in_one_step() {
    use stratalith_core::{Command, EditorEngine};
    use stratalith_markdown::BlockAction;
    let md = tables();
    let source = "| a | b |\n| :--- | ---: |\n| **one** | two |\n";
    for (action, expected) in [
        (BlockAction::DeleteColumn, "| b |\n| ---: |\n| two |\n"),
        (BlockAction::DeleteRow, "| a | b |\n| :--- | ---: |\n"),
        (
            BlockAction::MoveRow(0),
            "| **one** | two |\n| :--- | ---: |\n| a | b |\n",
        ),
        (
            BlockAction::MoveColumn(2),
            "| b | a |\n| ---: | :--- |\n| two | **one** |\n",
        ),
        (
            BlockAction::InsertColumn(1),
            "| a |  | b |\n| :--- | --- | ---: |\n| **one** |  | two |\n",
        ),
    ] {
        let doc = md.parse(source).unwrap();
        let cell = doc
            .walk()
            .filter(|node| matches!(node.kind(), NodeKind::Paragraph(_)))
            .nth(2)
            .unwrap()
            .id();
        let mut editor = EditorEngine::new(
            doc,
            BlockSpan::caret(TextBlockPosition {
                block: cell,
                offset: 0,
                affinity: Affinity::Downstream,
            }),
        )
        .unwrap();
        let selection = editor.selection();
        let command = md.command(&editor, selection, action).unwrap();

        editor
            .execute_with_structure_check(command, selection, None, |before, after| {
                md.accepts_structure(before, after)
            })
            .unwrap();
        let edited = md.serialize(editor.document()).unwrap();
        editor
            .execute(Command::Undo, editor.selection(), None)
            .unwrap();
        let restored = md.serialize(editor.document()).unwrap();

        assert_eq!(edited, expected);
        assert_eq!(restored, source);
        assert_eq!(editor.selection(), selection);
    }
}

#[test]
fn shared_presentations_keep_extension_instances_distinct() {
    use stratalith_view::{PLAIN, Rule};
    let rules = super::styles(&PLAIN);

    let wiki = Rule::resolve(&rules.inlines, "example.wiki", "x", None).unwrap();
    let math = Rule::resolve(&rules.inlines, "example.math", "x", None).unwrap();
    let page_break = Rule::resolve(&rules.blocks, "example.page-break", "", None);

    assert_eq!(wiki.color, Some(PLAIN.link_color));
    assert!(!wiki.italic);
    assert!(math.italic);
    assert_eq!(math.color, None);
    assert!(page_break.is_none());
    for id in ["example.display", "example.mermaid"] {
        let caption = Rule::resolve(&rules.blocks, id, "", Some("caption")).unwrap();
        let root = Rule::resolve(&rules.blocks, id, "", None);

        assert!(caption.centered);
        assert!(root.is_none());
    }
}

#[test]
fn slash_entries_insert_blocks_in_one_undo_step() {
    use stratalith_core::{Command, EditorEngine};
    use stratalith_document::builder::{document, paragraph};
    let md = super::dialect();
    for entry in md.search_slash("") {
        let doc = document([paragraph([])]).unwrap();
        let at = TextBlockPosition {
            block: doc.blocks()[0],
            offset: 0,
            affinity: Affinity::Downstream,
        };
        let mut editor = EditorEngine::new(doc, BlockSpan::caret(at)).unwrap();
        let selection = editor.selection();
        let command = md
            .slash_command(&editor, selection, entry.name)
            .unwrap()
            .unwrap();

        editor
            .execute_with_structure_check(command, selection, None, |before, after| {
                md.accepts_structure(before, after)
            })
            .unwrap();
        let inserted = editor.document().walk().next().unwrap().kind().clone();
        let output = md.serialize(editor.document()).expect(entry.name);
        editor
            .execute(Command::Undo, editor.selection(), None)
            .unwrap();

        assert!(!output.is_empty());
        assert!(
            !matches!(inserted, NodeKind::Paragraph(_)),
            "{}",
            entry.name
        );
        assert_eq!(editor.document().walk().count(), 1);
        assert_eq!(editor.view().selection_positions(), BlockSpan::caret(at));
    }
}

#[test]
fn todo_marker_survives_export() {
    let md = super::dialect();
    let doc = md.parse("- [ ] Read\n- [x] Write").unwrap();

    let source = md.serialize(&doc).unwrap();

    assert_eq!(source, "- [ ] Read\n- [x] Write\n");
}

#[test]
fn paragraph_exits_skip_fixed_structure_and_preserve_nested_containers() {
    use stratalith_markdown::ParagraphIntent;
    let md = super::dialect();
    for source in [
        "$$\nx\n$$",
        "```mermaid\na --> b\n```",
        "| a | b |\n| --- | --- |\n| c | d |",
        "> nested",
        "- list",
    ] {
        let doc = md.parse(&format!(":::note\n{source}\n:::")).unwrap();
        let root = doc.blocks()[0];
        let child = doc.node(root).unwrap().children()[0];
        let block = doc
            .walk()
            .filter(|node| matches!(node.kind(), NodeKind::CodeBlock(_) | NodeKind::Paragraph(_)))
            .last()
            .unwrap()
            .id();

        let stops = (0..3)
            .filter_map(|level| {
                md.paragraph_exit(&doc, block, ParagraphIntent::Down(level), "")
                    .map(|exit| exit.after)
            })
            .collect::<Vec<_>>();

        assert_eq!(stops, [child, root], "{source}");
    }
}

#[test]
fn paragraph_shortcut_inserts_between_existing_siblings() {
    use stratalith_core::EditorEngine;
    use stratalith_markdown::ParagraphIntent;
    let md = super::dialect();
    let doc = md.parse("# first\n\nlast").unwrap();
    let block = doc.blocks()[0];
    let at = TextBlockPosition {
        block,
        offset: 2,
        affinity: Affinity::Downstream,
    };
    let mut editor = EditorEngine::new(doc, BlockSpan::caret(at)).unwrap();

    let preview = md.paragraph_exit(editor.document(), block, ParagraphIntent::Down(0), "");
    let exit = md
        .paragraph_exit(editor.document(), block, ParagraphIntent::Insert, "段落")
        .unwrap();
    editor
        .execute(exit.command, editor.selection(), None)
        .unwrap();
    let result = md.serialize(editor.document()).unwrap();

    assert!(preview.is_none());
    assert_eq!(result, "# first\n\n段落\n\nlast\n");
    assert_eq!(editor.view().selection_positions().focus().offset, 2);
}

#[test]
fn deleting_exit_paragraph_preserves_previous_subtree_and_restores_caret() {
    use stratalith_core::{Command, EditorEngine};
    use stratalith_markdown::{BlockAction, ParagraphIntent};
    let md = super::dialect();
    for source in [
        ":::warning\n```\n日本語😀\n```\n:::",
        "```rs\na\nb\n```",
        "$$\nx\n$$",
        "```mermaid\na --> b\n```",
        "| a | b |\n| --- | --- |\n| c | d |",
        "> quoted",
        "- nested",
        "# title",
    ] {
        for action in [BlockAction::Backspace, BlockAction::Delete] {
            let doc = md.parse(source).unwrap();
            let before = md.serialize(&doc).unwrap();
            let block = doc
                .walk()
                .filter(|node| node.kind().is_text_block())
                .last()
                .unwrap()
                .id();
            let offset = stratalith_document::TextBlock::new(&doc, block)
                .unwrap()
                .cursor_len();
            let caret = TextBlockPosition {
                block,
                offset,
                affinity: Affinity::Upstream,
            };
            let mut editor = EditorEngine::new(doc, BlockSpan::caret(caret)).unwrap();
            let exit = md
                .paragraph_exit(editor.document(), block, ParagraphIntent::Insert, "")
                .unwrap();
            editor
                .execute(exit.command, editor.selection(), None)
                .unwrap();
            let inserted = editor.snapshot();
            let delete = md.command(&editor, editor.selection(), action).unwrap();

            editor
                .execute_with_structure_check(delete, editor.selection(), None, |a, b| {
                    md.accepts_structure(a, b)
                })
                .unwrap();
            let after = md.serialize(editor.document());
            let focus = editor.view().selection_positions().focus();
            editor
                .execute(Command::Undo, editor.selection(), None)
                .unwrap();
            let undone = editor.snapshot();

            assert_eq!(focus.block, block, "{source}");
            assert_eq!(focus.offset, offset, "{source}");
            assert_eq!(after.unwrap(), before);
            assert_eq!(undone, inserted);
        }
    }
}

#[test]
fn forward_delete_at_code_end_removes_only_following_empty_paragraph() {
    use stratalith_core::{Command, EditorEngine};
    use stratalith_markdown::ParagraphIntent;
    let md = super::dialect();
    let doc = md.parse(":::warning\n```\nfoo\n```\n:::").unwrap();
    let block = doc.node(doc.blocks()[0]).unwrap().children()[0];
    let at = TextBlockPosition {
        block,
        offset: 4,
        affinity: Affinity::Upstream,
    };
    let mut editor = EditorEngine::new(doc, BlockSpan::caret(at)).unwrap();
    let before = editor.snapshot();
    let exit = md
        .paragraph_exit(editor.document(), block, ParagraphIntent::Insert, "")
        .unwrap();
    editor
        .execute(exit.command, editor.selection(), None)
        .unwrap();
    let target = editor.view().track_selection(BlockSpan::caret(at)).unwrap();

    editor.execute(Command::Delete, target, None).unwrap();
    let after = editor.snapshot();

    assert_eq!(after, before);
}
