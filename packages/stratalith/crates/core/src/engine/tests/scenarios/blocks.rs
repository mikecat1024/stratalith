use super::*;

#[stratalith_macros::stratest]
#[case::hard_break_inside_bullet_item_keeps_one_item(
    // ```markdown
    // - ab$$CD
    // ```
    Scenario::new([block(
        BlockKind::List(kind::List{
            kind: ListKind::Bullet,
            tight: true,
        }),
        [block(BlockKind::ListItem(kind::ListItem), [paragraph([text("abCD")])])],
    )])
    .at(&[0, 0, 0], 2),
    [(
        Command::InsertHardBreak,
        // ```markdown
        // - ab\
        //   $$CD
        // ```
        Scenario::new([block(
            BlockKind::List(kind::List{
                kind: ListKind::Bullet,
                tight: true,
            }),
            [block(
                BlockKind::ListItem(kind::ListItem),
                [paragraph([
                    text("ab"),
                    inline(InlineKind::HardBreak(kind::HardBreak), []),
                    text("CD"),
                ])],
            )],
        )])
        .at(&[0, 0, 0], 3),
    )],
)]
#[case::hard_break_inside_quote_keeps_one_paragraph(
    // ```markdown
    // > ab$$CD
    // ```
    Scenario::new([block(BlockKind::BlockQuote(kind::BlockQuote), [paragraph([text("abCD")])])]).at(&[0, 0], 2),
    [(
        Command::InsertHardBreak,
        // ```markdown
        // > ab\
        // > $$CD
        // ```
        Scenario::new([block(
            BlockKind::BlockQuote(kind::BlockQuote),
            [paragraph([
                text("ab"),
                inline(InlineKind::HardBreak(kind::HardBreak), []),
                text("CD"),
            ])],
        )])
        .at(&[0, 0], 3),
    )],
)]
#[case::enter_after_heading_creates_paragraph(
    // ```markdown
    // # Heading$$
    // ```
    Scenario::new([text_block(
        BlockKind::Heading(kind::Heading{
            level: HeadingLevel::H1,
        }),
        [text("Heading")],
    )])
    .at(&[0], 7),
    [(
        Command::Enter,
        // ```markdown
        // # Heading
        //
        // $$
        // ```
        Scenario::new([
            text_block(
                BlockKind::Heading(kind::Heading{
                    level: HeadingLevel::H1,
                }),
                [text("Heading")],
            ),
            paragraph([]),
        ])
        .at(&[1], 0),
    )],
)]
#[case::enter_in_middle_of_heading_creates_paragraph_with_suffix(
    // ```markdown
    // # ab$$CD
    // ```
    Scenario::new([text_block(
        BlockKind::Heading(kind::Heading{
            level: HeadingLevel::H1,
        }),
        [text("abCD")],
    )])
    .at(&[0], 2),
    [(
        Command::Enter,
        // ```markdown
        // # ab
        //
        // $$CD
        // ```
        Scenario::new([
            text_block(
                BlockKind::Heading(kind::Heading{
                    level: HeadingLevel::H1,
                }),
                [text("ab")],
            ),
            paragraph([text("CD")]),
        ])
        .at(&[1], 0),
    )],
)]
#[case::enter_at_heading_start_inserts_paragraph_before_heading(
    // ```markdown
    // # $$abcd
    // ```
    Scenario::new([text_block(
        BlockKind::Heading(kind::Heading{
            level: HeadingLevel::H1,
        }),
        [text("abcd")],
    )])
    .at(&[0], 0),
    [(
        Command::Enter,
        // The first block is an empty paragraph.
        // ```markdown
        //
        // # $$abcd
        // ```
        Scenario::new([
            paragraph([]),
            text_block(
                BlockKind::Heading(kind::Heading{
                    level: HeadingLevel::H1,
                }),
                [text("abcd")],
            ),
        ])
        .at(&[1], 0),
    )],
)]
#[case::enter_on_empty_heading_turns_it_into_a_paragraph(
    Scenario::new([
        text_block(
            BlockKind::Heading(kind::Heading{
                level: HeadingLevel::H1,
            }),
            [],
        ),
        paragraph([text("after")]),
    ])
    .at(&[0], 0),
    [(
        Command::Enter,
        Scenario::new([paragraph([]), paragraph([text("after")])]).at(&[0], 0),
    )],
)]
#[case::backspace_on_only_empty_heading_leaves_empty_paragraph(
    Scenario::new([text_block(
        BlockKind::Heading(kind::Heading{
            level: HeadingLevel::H1,
        }),
        [],
    )])
    .at(&[0], 0),
    [(
        Command::Backspace,
        Scenario::new([paragraph([])]).at(&[0], 0),
    )],
)]
#[case::backspace_at_heading_start_joins_previous_plain_paragraph(
    // ```markdown
    // before
    //
    // # $$abcd
    // ```
    Scenario::new([
        paragraph([text("before")]),
        text_block(
            BlockKind::Heading(kind::Heading{
                level: HeadingLevel::H1,
            }),
            [text("abcd")],
        ),
    ])
    .at(&[1], 0),
    [(
        Command::Backspace,
        // ```markdown
        // before$$abcd
        // ```
        Scenario::new([paragraph([text("beforeabcd")])]).at(&[0], 6),
    )],
)]
#[case::enter_after_quote_creates_plain_paragraph(
    // ```markdown
    // > abcd$$
    // ```
    Scenario::new([block(BlockKind::BlockQuote(kind::BlockQuote), [paragraph([text("abcd")])])]).at(&[0, 0], 4),
    [(
        Command::Enter,
        // ```markdown
        // > abcd
        //
        // $$
        // ```
        Scenario::new([
            block(BlockKind::BlockQuote(kind::BlockQuote), [paragraph([text("abcd")])]),
            paragraph([]),
        ])
        .at(&[1], 0),
    )],
)]
#[case::enter_in_middle_of_quote_moves_suffix_to_plain_paragraph(
    // ```markdown
    // > ab$$cd
    // ```
    Scenario::new([block(BlockKind::BlockQuote(kind::BlockQuote), [paragraph([text("abcd")])])]).at(&[0, 0], 2),
    [(
        Command::Enter,
        // ```markdown
        // > ab
        //
        // $$cd
        // ```
        Scenario::new([
            block(BlockKind::BlockQuote(kind::BlockQuote), [paragraph([text("ab")])]),
            paragraph([text("cd")]),
        ])
        .at(&[1], 0),
    )],
)]
#[case::backspace_at_quote_start_joins_previous_plain_paragraph(
    // ```markdown
    // before
    //
    // > $$abcd
    // ```
    Scenario::new([
        paragraph([text("before")]),
        block(BlockKind::BlockQuote(kind::BlockQuote), [paragraph([text("abcd")])]),
    ])
    .at(&[1, 0], 0),
    [(
        Command::Backspace,
        // ```markdown
        // before$$abcd
        // ```
        Scenario::new([paragraph([text("beforeabcd")])]).at(&[0], 6),
    )],
)]
#[case::enter_inside_code_keeps_newline_in_code_block(
    // ````markdown
    // ```
    // ab$$CD
    // ```
    // ````
    Scenario::new([block(
        BlockKind::CodeBlock(kind::CodeBlock{
            language: None,
            code: "abCD".into(),
        }),
        [],
    )])
    .at(&[0], 2),
    [(
        Command::Enter,
        // ````markdown
        // ```
        // ab
        // $$CD
        // ```
        // ````
        Scenario::new([block(
            BlockKind::CodeBlock(kind::CodeBlock{
                language: None,
                code: "ab\nCD".into(),
            }),
            [],
        )])
        .at(&[0], 3),
    )],
)]
#[case::delete_at_paragraph_end_joins_following_heading_as_plain_text(
    // ```markdown
    // before$$
    //
    // # abcd
    // ```
    Scenario::new([
        paragraph([text("before")]),
        text_block(
            BlockKind::Heading(kind::Heading{
                level: HeadingLevel::H1,
            }),
            [text("abcd")],
        ),
    ])
    .at(&[0], 6),
    [(
        Command::Delete,
        // ```markdown
        // before$$abcd
        // ```
        Scenario::new([paragraph([text("beforeabcd")])]).at(&[0], 6),
    )],
)]
#[case::delete_at_paragraph_end_joins_following_quote_as_plain_text(
    // ```markdown
    // before$$
    //
    // > abcd
    // ```
    Scenario::new([
        paragraph([text("before")]),
        block(BlockKind::BlockQuote(kind::BlockQuote), [paragraph([text("abcd")])]),
    ])
    .at(&[0], 6),
    [(
        Command::Delete,
        // ```markdown
        // before$$abcd
        // ```
        Scenario::new([paragraph([text("beforeabcd")])]).at(&[0], 6),
    )],
)]
#[case::delete_at_paragraph_end_joins_first_bullet_and_keeps_rest_of_list(
    // ```markdown
    // before$$
    //
    // - abcd
    // - next
    // ```
    Scenario::new([
        paragraph([text("before")]),
        block(
            BlockKind::List(kind::List{
                kind: ListKind::Bullet,
                tight: true,
            }),
            [
                block(BlockKind::ListItem(kind::ListItem), [paragraph([text("abcd")])]),
                block(BlockKind::ListItem(kind::ListItem), [paragraph([text("next")])]),
            ],
        ),
    ])
    .at(&[0], 6),
    [(
        Command::Delete,
        // ```markdown
        // before$$abcd
        //
        // - next
        // ```
        Scenario::new([
            paragraph([text("beforeabcd")]),
            block(
                BlockKind::List(kind::List{
                    kind: ListKind::Bullet,
                    tight: true,
                }),
                [block(BlockKind::ListItem(kind::ListItem), [paragraph([text("next")])])],
            ),
        ])
        .at(&[0], 6),
    )],
)]
#[case::enter_replaces_heading_selection_with_split(
    // ```markdown
    // # ab[|kill|]xy
    // ```
    Scenario::new([text_block(
        BlockKind::Heading(kind::Heading{
            level: HeadingLevel::H1,
        }),
        [text("abkillxy")],
    )])
    .select(&[0], 2..6),
    [(
        Command::Enter,
        // ```markdown
        // # ab
        //
        // $$xy
        // ```
        Scenario::new([
            text_block(
                BlockKind::Heading(kind::Heading{
                    level: HeadingLevel::H1,
                }),
                [text("ab")],
            ),
            paragraph([text("xy")]),
        ])
        .at(&[1], 0),
    )],
)]
#[case::enter_replaces_bullet_item_selection_with_split(
    // ```markdown
    // - cd[|mark|]uv
    // ```
    Scenario::new([block(
        BlockKind::List(kind::List{
            kind: ListKind::Bullet,
            tight: true,
        }),
        [block(BlockKind::ListItem(kind::ListItem), [paragraph([text("cdmarkuv")])])],
    )])
    .select(&[0, 0, 0], 2..6),
    [(
        Command::Enter,
        // ```markdown
        // - cd
        // - $$uv
        // ```
        Scenario::new([block(
            BlockKind::List(kind::List{
                kind: ListKind::Bullet,
                tight: true,
            }),
            [
                block(BlockKind::ListItem(kind::ListItem), [paragraph([text("cd")])]),
                block(BlockKind::ListItem(kind::ListItem), [paragraph([text("uv")])]),
            ],
        )])
        .at(&[0, 1, 0], 0),
    )],
)]
#[case::enter_at_quote_start_inserts_paragraph_and_keeps_caret_in_quote(
    // ```markdown
    // > $$anchor
    // ```
    Scenario::new([block(BlockKind::BlockQuote(kind::BlockQuote), [paragraph([text("anchor")])])]).at(&[0, 0], 0),
    [(
        Command::Enter,
        // The first block is an empty paragraph.
        // ```markdown
        //
        // > $$anchor
        // ```
        Scenario::new([
            paragraph([]),
            block(BlockKind::BlockQuote(kind::BlockQuote), [paragraph([text("anchor")])]),
        ])
        .at(&[1, 0], 0),
    )],
)]
#[case::enter_on_empty_quote_changes_it_to_paragraph(
    // ```markdown
    // > $$
    // ```
    Scenario::new([block(BlockKind::BlockQuote(kind::BlockQuote), [paragraph([])])]).at(&[0, 0], 0),
    [(
        Command::Enter,
        // ```markdown
        // $$
        // ```
        Scenario::new([paragraph([])]),
    )],
)]
#[case::backspace_at_start_of_nonempty_code_stays_in_code(
    // ````markdown
    // before
    //
    // ```
    // $$program
    // ```
    // ````
    Scenario::new([
        paragraph([text("before")]),
        block(
            BlockKind::CodeBlock(kind::CodeBlock{
                language: None,
                code: "program".into(),
            }),
            [],
        ),
    ])
    .at(&[1], 0),
    [(
        Command::Backspace,
        // ````markdown
        // before
        //
        // ```
        // $$program
        // ```
        // ````
        Scenario::new([
            paragraph([text("before")]),
            block(
                BlockKind::CodeBlock(kind::CodeBlock{
                    language: None,
                    code: "program".into(),
                }),
                [],
            ),
        ])
        .at(&[1], 0),
    )],
)]
#[case::emphasis_delimiter_inside_code_stays_literal(
    // ````markdown
    // ```
    // **bold*$$
    // ```
    // ````
    Scenario::new([block(
        BlockKind::CodeBlock(kind::CodeBlock{
            language: None,
            code: "**bold*".into(),
        }),
        [],
    )])
    .at(&[0], 7),
    [(
        Command::InsertText("*".into()),
        // ````markdown
        // ```
        // **bold**$$
        // ```
        // ````
        Scenario::new([block(
            BlockKind::CodeBlock(kind::CodeBlock{
                language: None,
                code: "**bold**".into(),
            }),
            [],
        )])
        .at(&[0], 8)
        .with_caret_affinity(Affinity::Upstream),
    )],
)]
#[case::hard_break_inside_heading_one(
    // ```markdown
    // alpha$$beta
    // ===
    // ```
    Scenario::new([text_block(
        BlockKind::Heading(kind::Heading{
            level: HeadingLevel::H1,
        }),
        [text("alphabeta")],
    )])
    .at(&[0], 5),
    [(
        Command::InsertHardBreak,
        // ```markdown
        // alpha\
        // $$beta
        // ===
        // ```
        Scenario::new([text_block(
            BlockKind::Heading(kind::Heading{
                level: HeadingLevel::H1,
            }),
            [
                text("alpha"),
                inline(InlineKind::HardBreak(kind::HardBreak), []),
                text("beta"),
            ],
        )])
        .at(&[0], 6),
    )],
)]
#[case::hard_break_inside_heading_two(
    // ```markdown
    // alpha$$beta
    // ---
    // ```
    Scenario::new([text_block(
        BlockKind::Heading(kind::Heading{
            level: HeadingLevel::H2,
        }),
        [text("alphabeta")],
    )])
    .at(&[0], 5),
    [(
        Command::InsertHardBreak,
        // ```markdown
        // alpha\
        // $$beta
        // ---
        // ```
        Scenario::new([text_block(
            BlockKind::Heading(kind::Heading{
                level: HeadingLevel::H2,
            }),
            [
                text("alpha"),
                inline(InlineKind::HardBreak(kind::HardBreak), []),
                text("beta"),
            ],
        )])
        .at(&[0], 6),
    )],
)]
#[case::backspace_removes_last_newline_before_exiting_code(
    Scenario::new([rust_code("\n")]).at(&[0], 1),
    [
        (Command::Backspace, Scenario::new([rust_code("")]).at(&[0], 0)),
        (Command::Backspace, Scenario::new([paragraph([])]).at(&[0], 0)),
        (Command::Undo, Scenario::new([rust_code("")]).at(&[0], 0)),
        (Command::Undo, Scenario::new([rust_code("\n")]).at(&[0], 1)),
    ],
)]
#[case::delete_removes_one_newline_at_a_time(
    Scenario::new([rust_code("\n\n\n")]).at(&[0], 1),
    [
        (Command::Delete, Scenario::new([rust_code("\n\n")]).at(&[0], 1)),
        (Command::Delete, Scenario::new([rust_code("\n")]).at(&[0], 1)),
        (Command::Delete, Scenario::new([rust_code("\n")]).at(&[0], 1)),
    ],
)]
#[case::blank_code_does_not_consume_adjacent_text_at_boundaries(
    Scenario::new([paragraph([text("before")]),rust_code("\n"),paragraph([text("after")])]).at(&[1],0),
    [(Command::Backspace,Scenario::new([paragraph([text("before")]),rust_code("\n"),paragraph([text("after")])]).at(&[1],0))],
)]
#[case::deleting_selected_newlines_keeps_code(
    Scenario::new([rust_code("\n\n")]).select(&[0],0..2),
    [(Command::Delete,Scenario::new([rust_code("")]).at(&[0],0))],
)]
#[case::hard_break_at_code_start(
    Scenario::new([rust_code("abc")]).at(&[0], 0),
    [(Command::InsertHardBreak, Scenario::new([rust_code("\nabc")]).at(&[0], 1))],
)]
#[case::hard_break_at_code_end(
    Scenario::new([rust_code("abc")]).at(&[0], 3),
    [(Command::InsertHardBreak, Scenario::new([rust_code("abc\n")]).at(&[0], 4))],
)]
#[case::hard_break_in_empty_code(
    Scenario::new([rust_code("")]).at(&[0], 0),
    [(Command::InsertHardBreak, Scenario::new([rust_code("\n")]).at(&[0], 1))],
)]
#[case::hard_break_in_code_and_type_before_suffix(
    Scenario::new([rust_code("€😀b")]).at(&[0], 1),
    [
        (Command::InsertHardBreak, Scenario::new([rust_code("€\n😀b")]).at(&[0], 2)),
        (
            Command::InsertText("X".into()),
            Scenario::new([rust_code("€\nX😀b")]).at(&[0], 3)
                .with_caret_affinity(Affinity::Upstream),
        ),
    ],
)]
#[case::hard_break_replaces_selected_code_inside_quote(
    Scenario::new([block(BlockKind::BlockQuote(kind::BlockQuote), [rust_code("abcde")])])
        .select(&[0, 0], 1..3),
    [
        (
            Command::InsertHardBreak,
            Scenario::new([block(BlockKind::BlockQuote(kind::BlockQuote), [rust_code("a\nde")])])
                .at(&[0, 0], 2),
        ),
        (
            Command::Undo,
            Scenario::new([block(BlockKind::BlockQuote(kind::BlockQuote), [rust_code("abcde")])])
                .select(&[0, 0], 1..3),
        ),
        (
            Command::Redo,
            Scenario::new([block(BlockKind::BlockQuote(kind::BlockQuote), [rust_code("a\nde")])])
                .at(&[0, 0], 2),
        ),
    ],
)]
#[case::hard_break_preserves_newlines_in_code_suffix(
    Scenario::new([rust_code("ab\ncd")]).at(&[0], 1),
    [(Command::InsertHardBreak, Scenario::new([rust_code("a\nb\ncd")]).at(&[0], 2))],
)]
fn scenario(#[case] input: Scenario, #[case] steps: impl IntoIterator<Item = (Command, Scenario)>) {
    run(input, steps);
}
