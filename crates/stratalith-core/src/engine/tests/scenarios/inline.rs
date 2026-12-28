use super::*;

#[stratalith_macros::stratest]
#[case::bold_with_two_asterisks(
    // ```markdown
    // $$
    // ```
    Scenario::new([paragraph([])]),
    {
        // ```markdown
        // \*\*bold\*$$
        // ```
        let typing = "**bold*"
            .char_indices()
            .enumerate()
            .map(move |(index, (start, character))| {
                let prefix = &"**bold*"[..start + character.len_utf8()];
                (
                    Command::InsertText(character.to_string()),
                    Scenario::new([paragraph([text(prefix)])]).at(&[0], index + 1)
                        .with_caret_affinity(Affinity::Upstream),
                )
            });
        // ```markdown
        // **bold**tail$$
        // ```
        let tail = "tail"
            .char_indices()
            .enumerate()
            .map(move |(index, (start, character))| {
                let prefix = &"tail"[..start + character.len_utf8()];
                (
                    Command::InsertText(character.to_string()),
                    Scenario::new([paragraph([strong([text("bold")]), text(prefix)])]).at(&[0], 4 + index + 1)
                        .with_caret_affinity(Affinity::Upstream),
                )
            });
        typing
            .chain([(
                Command::InsertText("*".into()),
                // ```markdown
                // **bold**$$
                // ```
                Scenario::new([paragraph([strong([text("bold")])])]).at(&[0], 4),
            )])
            .chain(tail)
    },
)]
#[case::italic_with_one_asterisk(
    // ```markdown
    // $$
    // ```
    Scenario::new([paragraph([])]),
    {
        // ```markdown
        // \*italic$$
        // ```
        let typing = "*italic"
            .char_indices()
            .enumerate()
            .map(move |(index, (start, character))| {
                let prefix = &"*italic"[..start + character.len_utf8()];
                (
                    Command::InsertText(character.to_string()),
                    Scenario::new([paragraph([text(prefix)])]).at(&[0], index + 1)
                        .with_caret_affinity(Affinity::Upstream),
                )
            });
        // ```markdown
        // *italic*tail$$
        // ```
        let tail = "tail"
            .char_indices()
            .enumerate()
            .map(move |(index, (start, character))| {
                let prefix = &"tail"[..start + character.len_utf8()];
                (
                    Command::InsertText(character.to_string()),
                    Scenario::new([paragraph([emphasis([text("italic")]), text(prefix)])]).at(&[0], 6 + index + 1)
                        .with_caret_affinity(Affinity::Upstream),
                )
            });
        typing
            .chain([(
                Command::InsertText("*".into()),
                // ```markdown
                // *italic*$$
                // ```
                Scenario::new([paragraph([emphasis([text("italic")])])]).at(&[0], 6),
            )])
            .chain(tail)
    },
)]
#[case::inline_code_with_one_backtick(
    // ```markdown
    // $$
    // ```
    Scenario::new([paragraph([])]),
    {
        // ```markdown
        // \`code$$
        // ```
        let typing = "`code"
            .char_indices()
            .enumerate()
            .map(move |(index, (start, character))| {
                let prefix = &"`code"[..start + character.len_utf8()];
                (
                    Command::InsertText(character.to_string()),
                    Scenario::new([paragraph([text(prefix)])]).at(&[0], index + 1)
                        .with_caret_affinity(Affinity::Upstream),
                )
            });
        // ```markdown
        // `code`tail$$
        // ```
        let tail = "tail"
            .char_indices()
            .enumerate()
            .map(move |(index, (start, character))| {
                let prefix = &"tail"[..start + character.len_utf8()];
                (
                    Command::InsertText(character.to_string()),
                    Scenario::new([paragraph([
                        inline(InlineKind::Code(kind::Code("code".into())), []),
                        text(prefix),
                    ])]).at(&[0], 4 + index + 1).with_caret_affinity(Affinity::Upstream),
                )
            });
        typing
            .chain([(
                Command::InsertText("`".into()),
                // ```markdown
                // `code`$$
                // ```
                Scenario::new([paragraph([inline(InlineKind::Code(kind::Code("code".into())), [])])]).at(&[0], 4),
            )])
            .chain(tail)
    },
)]
#[case::punctuation_before_and_after_italic(
    // ```markdown
    // $$
    // ```
    Scenario::new([paragraph([])]),
    {
        // ```markdown
        // pre \(\*x$$
        // ```
        let typing = "pre (*x"
            .char_indices()
            .enumerate()
            .map(move |(index, (start, character))| {
                let prefix = &"pre (*x"[..start + character.len_utf8()];
                (
                    Command::InsertText(character.to_string()),
                    Scenario::new([paragraph([text(prefix)])]).at(&[0], index + 1)
                        .with_caret_affinity(Affinity::Upstream),
                )
            });
        typing.chain([
            (
                Command::InsertText("*".into()),
                // ```markdown
                // pre (*x*$$
                // ```
                Scenario::new([paragraph([text("pre ("), emphasis([text("x")])])]).at(&[0], 6),
            ),
            (
                Command::InsertText(")".into()),
                // ```markdown
                // pre (*x*)$$
                // ```
                Scenario::new([paragraph([text("pre ("), emphasis([text("x")]), text(")")])]).at(&[0], 7)
                    .with_caret_affinity(Affinity::Upstream),
            ),
        ])
    },
)]
#[case::inline_code_between_plain_words(
    // ```markdown
    // $$
    // ```
    Scenario::new([paragraph([])]),
    {
        // ```markdown
        // pre \`x$$
        // ```
        let typing = "pre `x"
            .char_indices()
            .enumerate()
            .map(move |(index, (start, character))| {
                let prefix = &"pre `x"[..start + character.len_utf8()];
                (
                    Command::InsertText(character.to_string()),
                    Scenario::new([paragraph([text(prefix)])]).at(&[0], index + 1)
                        .with_caret_affinity(Affinity::Upstream),
                )
            });
        // ```markdown
        // pre `x` again$$
        // ```
        let tail = " again"
            .char_indices()
            .enumerate()
            .map(move |(index, (start, character))| {
                let prefix = &" again"[..start + character.len_utf8()];
                (
                    Command::InsertText(character.to_string()),
                    Scenario::new([paragraph([
                        text("pre "),
                        inline(InlineKind::Code(kind::Code("x".into())), []),
                        text(prefix),
                    ])]).at(&[0], 5 + index + 1).with_caret_affinity(Affinity::Upstream),
                )
            });
        typing
            .chain([(
                Command::InsertText("`".into()),
                // ```markdown
                // pre `x`$$
                // ```
                Scenario::new([paragraph([text("pre "), inline(InlineKind::Code(kind::Code("x".into())), [])])]).at(&[0], 5),
            )])
            .chain(tail)
    },
)]
#[case::complete_bold_span(
    // ```markdown
    // $$
    // ```
    Scenario::new([paragraph([])]),
    [
        (
            Command::InsertText("**paste**".into()),
            // ```markdown
            // **paste**$$
            // ```
            Scenario::new([paragraph([strong([text("paste")])])]).at(&[0], 5),
        ),
    ],
)]
#[case::underscore_emphasis_and_strong_in_committed_fragment(
    // ```markdown
    // $$
    // ```
    Scenario::new([paragraph([])]),
    [
        (
            Command::InsertText("_italic_ __bold__".into()),
            // ```markdown
            // _italic_ __bold__$$
            // ```
            Scenario::new([paragraph([
                emphasis([text("italic")]),
                text(" "),
                strong([text("bold")]),
            ])])
            .at(&[0], 11),
        ),
    ],
)]
#[case::strong_in_heading(
    // ```markdown
    // # \*\*head\*$$
    // ```
    Scenario::new([text_block(BlockKind::Heading(kind::Heading{ level: HeadingLevel::H1 }), [text("**head*")])])
    .at(&[0], 7)
    .with_caret_affinity(Affinity::Upstream),
    [
        (
            Command::InsertText("*".into()),
            // ```markdown
            // # **head**$$
            // ```
            Scenario::new([text_block(BlockKind::Heading(kind::Heading{ level: HeadingLevel::H1 }), [strong([text("head")])])])
            .at(&[0], 4),
        ),
        (
            Command::InsertText("tail".into()),
            // ```markdown
            // # **head**tail$$
            // ```
            Scenario::new([text_block(BlockKind::Heading(kind::Heading{ level: HeadingLevel::H1 }), [strong([text("head")]), text("tail")])])
            .at(&[0], 8)
            .with_caret_affinity(Affinity::Upstream),
        ),
    ],
)]
#[case::emphasis_in_quote(
    // ```markdown
    // > \*quote$$
    // ```
    Scenario::new([block(BlockKind::BlockQuote(kind::BlockQuote), [paragraph([text("*quote")])])])
    .at(&[0, 0], 6)
    .with_caret_affinity(Affinity::Upstream),
    [
        (
            Command::InsertText("*".into()),
            // ```markdown
            // > *quote*$$
            // ```
            Scenario::new([block(BlockKind::BlockQuote(kind::BlockQuote), [paragraph([emphasis([text("quote")])])])])
            .at(&[0, 0], 5),
        ),
        (
            Command::InsertText("tail".into()),
            // ```markdown
            // > *quote*tail$$
            // ```
            Scenario::new([block(BlockKind::BlockQuote(kind::BlockQuote), [paragraph([emphasis([text("quote")]), text("tail")])])])
            .at(&[0, 0], 9)
            .with_caret_affinity(Affinity::Upstream),
        ),
    ],
)]
#[case::code_in_bullet_item(
    // ```markdown
    // - \`list$$
    // ```
    Scenario::new([block(
        BlockKind::List(kind::List{
            kind: ListKind::Bullet,
            tight: true,
        }),
        [block(BlockKind::ListItem(kind::ListItem), [paragraph([text("`list")])])],
    )])
    .at(&[0, 0, 0], 5)
    .with_caret_affinity(Affinity::Upstream),
    [
        (
            Command::InsertText("`".into()),
            // ```markdown
            // - `list`$$
            // ```
            Scenario::new([block(
                BlockKind::List(kind::List{
                    kind: ListKind::Bullet,
                    tight: true,
                }),
                [block(BlockKind::ListItem(kind::ListItem), [paragraph([inline(InlineKind::Code(kind::Code("list".into())), [])])])],
            )])
            .at(&[0, 0, 0], 4),
        ),
        (
            Command::InsertText("tail".into()),
            // ```markdown
            // - `list`tail$$
            // ```
            Scenario::new([block(
                BlockKind::List(kind::List{
                    kind: ListKind::Bullet,
                    tight: true,
                }),
                [block(BlockKind::ListItem(kind::ListItem), [paragraph([inline(InlineKind::Code(kind::Code("list".into())), []), text("tail")])])],
            )])
            .at(&[0, 0, 0], 8)
            .with_caret_affinity(Affinity::Upstream),
        ),
    ],
)]
#[case::underscore_emphasis_in_bullet_item(
    // ```markdown
    // - \_one$$
    // ```
    Scenario::new([block(
        BlockKind::List(kind::List{
            kind: ListKind::Bullet,
            tight: true,
        }),
        [block(BlockKind::ListItem(kind::ListItem), [paragraph([text("_one")])])],
    )])
    .at(&[0, 0, 0], 4)
    .with_caret_affinity(Affinity::Upstream),
    [
        (
            Command::InsertText("_".into()),
            // ```markdown
            // - *one*$$
            // ```
            Scenario::new([block(
                BlockKind::List(kind::List{
                    kind: ListKind::Bullet,
                    tight: true,
                }),
                [block(BlockKind::ListItem(kind::ListItem), [paragraph([emphasis([text("one")])])])],
            )])
            .at(&[0, 0, 0], 3),
        ),
        (
            Command::InsertText("tail".into()),
            // ```markdown
            // - *one*tail$$
            // ```
            Scenario::new([block(
                BlockKind::List(kind::List{
                    kind: ListKind::Bullet,
                    tight: true,
                }),
                [block(BlockKind::ListItem(kind::ListItem), [paragraph([emphasis([text("one")]), text("tail")])])],
            )])
            .at(&[0, 0, 0], 7)
            .with_caret_affinity(Affinity::Upstream),
        ),
    ],
)]
#[case::double_underscore_strong_in_bullet_item(
    // ```markdown
    // - \_\_two\_$$
    // ```
    Scenario::new([block(
        BlockKind::List(kind::List{
            kind: ListKind::Bullet,
            tight: true,
        }),
        [block(BlockKind::ListItem(kind::ListItem), [paragraph([text("__two_")])])],
    )])
    .at(&[0, 0, 0], 6)
    .with_caret_affinity(Affinity::Upstream),
    [
        (
            Command::InsertText("_".into()),
            // ```markdown
            // - **two**$$
            // ```
            Scenario::new([block(
                BlockKind::List(kind::List{
                    kind: ListKind::Bullet,
                    tight: true,
                }),
                [block(BlockKind::ListItem(kind::ListItem), [paragraph([strong([text("two")])])])],
            )])
            .at(&[0, 0, 0], 3),
        ),
        (
            Command::InsertText("tail".into()),
            // ```markdown
            // - **two**tail$$
            // ```
            Scenario::new([block(
                BlockKind::List(kind::List{
                    kind: ListKind::Bullet,
                    tight: true,
                }),
                [block(BlockKind::ListItem(kind::ListItem), [paragraph([strong([text("two")]), text("tail")])])],
            )])
            .at(&[0, 0, 0], 7)
            .with_caret_affinity(Affinity::Upstream),
        ),
    ],
)]
#[case::bold_opening_attached_to_word(
    // ```markdown
    // $$
    // ```
    Scenario::new([paragraph([])]),
    // ```markdown
    // pre\*\*bold\*\*tail$$
    // ```
    "pre**bold**tail"
        .char_indices()
        .enumerate()
        .map(move |(index, (start, character))| {
            let prefix = &"pre**bold**tail"[..start + character.len_utf8()];
            (
                Command::InsertText(character.to_string()),
                Scenario::new([paragraph([text(prefix)])]).at(&[0], index + 1)
                    .with_caret_affinity(Affinity::Upstream),
            )
        }),
)]
#[case::italic_opening_attached_to_word(
    // ```markdown
    // $$
    // ```
    Scenario::new([paragraph([])]),
    // ```markdown
    // x\*y\*z$$
    // ```
    "x*y*z"
        .char_indices()
        .enumerate()
        .map(move |(index, (start, character))| {
            let prefix = &"x*y*z"[..start + character.len_utf8()];
            (
                Command::InsertText(character.to_string()),
                Scenario::new([paragraph([text(prefix)])]).at(&[0], index + 1)
                    .with_caret_affinity(Affinity::Upstream),
            )
        }),
)]
#[case::space_after_italic_opening(
    // ```markdown
    // $$
    // ```
    Scenario::new([paragraph([])]),
    // ```markdown
    // pre \* x\*$$
    // ```
    "pre * x*"
        .char_indices()
        .enumerate()
        .map(move |(index, (start, character))| {
            let prefix = &"pre * x*"[..start + character.len_utf8()];
            (
                Command::InsertText(character.to_string()),
                Scenario::new([paragraph([text(prefix)])]).at(&[0], index + 1)
                    .with_caret_affinity(Affinity::Upstream),
            )
        }),
)]
#[case::space_before_italic_closing(
    // ```markdown
    // $$
    // ```
    Scenario::new([paragraph([])]),
    // ```markdown
    // pre \*x \*$$
    // ```
    "pre *x *"
        .char_indices()
        .enumerate()
        .map(move |(index, (start, character))| {
            let prefix = &"pre *x *"[..start + character.len_utf8()];
            (
                Command::InsertText(character.to_string()),
                Scenario::new([paragraph([text(prefix)])]).at(&[0], index + 1)
                    .with_caret_affinity(Affinity::Upstream),
            )
        }),
)]
#[case::backslash_before_opening_asterisk(
    // ```markdown
    // $$
    // ```
    Scenario::new([paragraph([])]),
    // ```markdown
    // \\\*word\*$$
    // ```
    "\\*word*"
        .char_indices()
        .enumerate()
        .map(move |(index, (start, character))| {
            let prefix = &"\\*word*"[..start + character.len_utf8()];
            (
                Command::InsertText(character.to_string()),
                Scenario::new([paragraph([text(prefix)])]).at(&[0], index + 1)
                    .with_caret_affinity(Affinity::Upstream),
            )
        }),
)]
#[case::asterisk_delimiters_without_content(
    // ```markdown
    // $$
    // ```
    Scenario::new([paragraph([])]),
    // ```markdown
    // pre \*\*\*\*$$
    // ```
    "pre ****"
        .char_indices()
        .enumerate()
        .map(move |(index, (start, character))| {
            let prefix = &"pre ****"[..start + character.len_utf8()];
            (
                Command::InsertText(character.to_string()),
                Scenario::new([paragraph([text(prefix)])]).at(&[0], index + 1)
                    .with_caret_affinity(Affinity::Upstream),
            )
        }),
)]
#[case::double_backticks(
    // ```markdown
    // $$
    // ```
    Scenario::new([paragraph([])]),
    // ```markdown
    // \`\`code\`\`tail$$
    // ```
    "``code``tail"
        .char_indices()
        .enumerate()
        .map(move |(index, (start, character))| {
            let prefix = &"``code``tail"[..start + character.len_utf8()];
            (
                Command::InsertText(character.to_string()),
                Scenario::new([paragraph([text(prefix)])]).at(&[0], index + 1)
                    .with_caret_affinity(Affinity::Upstream),
            )
        }),
)]
#[case::space_on_both_sides_inside_backticks(
    // ```markdown
    // $$
    // ```
    Scenario::new([paragraph([])]),
    // ```markdown
    // pre \` x \`$$
    // ```
    "pre ` x `"
        .char_indices()
        .enumerate()
        .map(move |(index, (start, character))| {
            let prefix = &"pre ` x `"[..start + character.len_utf8()];
            (
                Command::InsertText(character.to_string()),
                Scenario::new([paragraph([text(prefix)])]).at(&[0], index + 1)
                    .with_caret_affinity(Affinity::Upstream),
            )
        }),
)]
#[case::double_tildes(
    // ```markdown
    // $$
    // ```
    Scenario::new([paragraph([])]),
    // ```markdown
    // \~\~strike\~\~tail$$
    // ```
    "~~strike~~tail"
        .char_indices()
        .enumerate()
        .map(move |(index, (start, character))| {
            let prefix = &"~~strike~~tail"[..start + character.len_utf8()];
            (
                Command::InsertText(character.to_string()),
                Scenario::new([paragraph([text(prefix)])]).at(&[0], index + 1)
                    .with_caret_affinity(Affinity::Upstream),
            )
        }),
)]
#[case::inline_markdown_link(
    // ```markdown
    // $$
    // ```
    Scenario::new([paragraph([])]),
    // ```markdown
    // \[label\]\(https://example.com\)$$
    // ```
    "[label](https://example.com)"
        .char_indices()
        .enumerate()
        .map(move |(index, (start, character))| {
            let prefix = &"[label](https://example.com)"[..start + character.len_utf8()];
            (
                Command::InsertText(character.to_string()),
                Scenario::new([paragraph([text(prefix)])]).at(&[0], index + 1)
                    .with_caret_affinity(Affinity::Upstream),
            )
        }),
)]
#[case::triple_asterisks_apply_bold_then_italic(
    // ```markdown
    // $$
    // ```
    Scenario::new([paragraph([])]),
    {
        // ```markdown
        // \*\*\*both\*$$
        // ```
        let typing = "***both*"
            .char_indices()
            .enumerate()
            .map(move |(index, (start, character))| {
                let prefix = &"***both*"[..start + character.len_utf8()];
                (
                    Command::InsertText(character.to_string()),
                    Scenario::new([paragraph([text(prefix)])]).at(&[0], index + 1)
                        .with_caret_affinity(Affinity::Upstream),
                )
            });
        // ```markdown
        // ***both***tail$$
        // ```
        let tail = "tail"
            .char_indices()
            .enumerate()
            .map(move |(index, (start, character))| {
                let prefix = &"tail"[..start + character.len_utf8()];
                (
                    Command::InsertText(character.to_string()),
                    Scenario::new([paragraph([emphasis([strong([text("both")])]), text(prefix)])]).at(&[0], 5 + index)
                        .with_caret_affinity(Affinity::Upstream),
                )
            });
        typing
            .chain([
                (
                    Command::InsertText("*".into()),
                    // ```markdown
                    // **\*both**$$
                    // ```
                    Scenario::new([paragraph([strong([text("*both")])])]).at(&[0], 5),
                ),
                (
                    Command::InsertText("*".into()),
                    // ```markdown
                    // ***both***$$
                    // ```
                    Scenario::new([paragraph([emphasis([strong([text("both")])])])]).at(&[0], 4),
                ),
            ])
            .chain(tail)
    },
)]
#[case::typing_closing_delimiter_before_existing_suffix_keeps_suffix_plain(
    // ```markdown
    // pre \*\*bold\*$$end
    // ```
    Scenario::new([paragraph([text("pre **bold*end")])]).at(&[0], 11),
    [
        (
            Command::InsertText("*".into()),
            // ```markdown
            // pre **bold**$$end
            // ```
            Scenario::new([paragraph([text("pre "), strong([text("bold")]), text("end")])]).at(&[0], 8),
        ),
    ],
)]
#[case::typing_italic_after_bold_preserves_both_marks(
    // ```markdown
    // $$
    // ```
    Scenario::new([paragraph([])]),
    {
        // ```markdown
        // pre \*\*x\*$$
        // ```
        let opening = "pre **x*"
            .char_indices()
            .enumerate()
            .map(move |(index, (start, character))| {
                let prefix = &"pre **x*"[..start + character.len_utf8()];
                (
                    Command::InsertText(character.to_string()),
                    Scenario::new([paragraph([text(prefix)])]).at(&[0], index + 1)
                        .with_caret_affinity(Affinity::Upstream),
                )
            });
        // ```markdown
        // pre **x** and \*y$$
        // ```
        let next_mark = " and *y"
            .char_indices()
            .enumerate()
            .map(move |(index, (start, character))| {
                let prefix = &" and *y"[..start + character.len_utf8()];
                (
                    Command::InsertText(character.to_string()),
                    Scenario::new([paragraph([text("pre "), strong([text("x")]), text(prefix)])]).at(&[0], 6 + index)
                        .with_caret_affinity(Affinity::Upstream),
                )
            });
        opening
            .chain([(
                Command::InsertText("*".into()),
                // ```markdown
                // pre **x**$$
                // ```
                Scenario::new([paragraph([text("pre "), strong([text("x")])])]).at(&[0], 5),
            )])
            .chain(next_mark)
            .chain([(
                Command::InsertText("*".into()),
                // ```markdown
                // pre **x** and *y*$$
                // ```
                Scenario::new([paragraph([
                    text("pre "), strong([text("x")]), text(" and "), emphasis([text("y")]),
                ])]).at(&[0], 11),
            )])
    },
)]
#[case::typing_closing_delimiter_bolds_unicode_at_scalar_offsets(
    // ```markdown
    // $$
    // ```
    Scenario::new([paragraph([])]),
    {
        // ```markdown
        // **€😀**tail$$
        // ```
        let tail = "tail"
            .char_indices()
            .enumerate()
            .map(move |(index, (start, character))| {
                let prefix = &"tail"[..start + character.len_utf8()];
                (
                    Command::InsertText(character.to_string()),
                    Scenario::new([paragraph([strong([text("€😀")]), text(prefix)])]).at(&[0], 3 + index)
                        .with_caret_affinity(Affinity::Upstream),
                )
            });
        [
            (
                Command::InsertText("*".into()),
                // ```markdown
                // \*$$
                // ```
                Scenario::new([paragraph([text("*")])]).at(&[0], 1)
                    .with_caret_affinity(Affinity::Upstream),
            ),
            (
                Command::InsertText("*".into()),
                // ```markdown
                // \*\*$$
                // ```
                Scenario::new([paragraph([text("**")])]).at(&[0], 2)
                    .with_caret_affinity(Affinity::Upstream),
            ),
            (
                Command::InsertText("€😀".into()),
                // ```markdown
                // \*\*€😀$$
                // ```
                Scenario::new([paragraph([text("**€😀")])]).at(&[0], 4)
                    .with_caret_affinity(Affinity::Upstream),
            ),
            (
                Command::InsertText("*".into()),
                // ```markdown
                // \*\*€😀\*$$
                // ```
                Scenario::new([paragraph([text("**€😀*")])]).at(&[0], 5)
                    .with_caret_affinity(Affinity::Upstream),
            ),
            (
                Command::InsertText("*".into()),
                // ```markdown
                // **€😀**$$
                // ```
                Scenario::new([paragraph([strong([text("€😀")])])]).at(&[0], 2),
            ),
        ]
        .into_iter()
        .chain(tail)
    },
)]
#[case::typing_closing_delimiter_bolds_across_a_hard_break(
    // ```markdown
    // $$
    // ```
    Scenario::new([paragraph([])]),
    {
        // ```markdown
        // \*\*between two$$
        // ```
        let before_break = "**between two"
            .char_indices()
            .enumerate()
            .map(move |(index, (start, character))| {
                let prefix = &"**between two"[..start + character.len_utf8()];
                (
                    Command::InsertText(character.to_string()),
                    Scenario::new([paragraph([text(prefix)])]).at(&[0], index + 1)
                        .with_caret_affinity(Affinity::Upstream),
                )
            });
        // ```markdown
        // \*\*between two\
        // lines\*$$
        // ```
        let after_break = "lines*"
            .char_indices()
            .enumerate()
            .map(move |(index, (start, character))| {
                let prefix = &"lines*"[..start + character.len_utf8()];
                (
                    Command::InsertText(character.to_string()),
                    Scenario::new([paragraph([
                        text("**between two"),
                        inline(InlineKind::HardBreak(kind::HardBreak), []),
                        text(prefix),
                    ])]).at(&[0], 15 + index).with_caret_affinity(Affinity::Upstream),
                )
            });
        before_break
            .chain([(
                Command::InsertHardBreak,
                // ```markdown
                // \*\*between two\
                // $$
                // ```
                Scenario::new([paragraph([text("**between two"), inline(InlineKind::HardBreak(kind::HardBreak), [])])]).at(&[0], 14),
            )])
            .chain(after_break)
            .chain([(
                Command::InsertText("*".into()),
                // ```markdown
                // **between two\
                // lines**$$
                // ```
                Scenario::new([paragraph([strong([
                    text("between two"),
                    inline(InlineKind::HardBreak(kind::HardBreak), []),
                    text("lines"),
                ])])]).at(&[0], 17),
            )])
    },
)]
#[case::undo_and_redo_inline_shortcut_toggle_formatting_and_literal_delimiters(
    // ```markdown
    // $$
    // ```
    Scenario::new([paragraph([])]),
    {
        // ```markdown
        // \*\*undo\*$$
        // ```
        let typing = "**undo*"
            .char_indices()
            .enumerate()
            .map(move |(index, (start, character))| {
                let prefix = &"**undo*"[..start + character.len_utf8()];
                (
                    Command::InsertText(character.to_string()),
                    Scenario::new([paragraph([text(prefix)])]).at(&[0], index + 1)
                        .with_caret_affinity(Affinity::Upstream),
                )
            });
        typing.chain([
            (
                Command::InsertText("*".into()),
                // ```markdown
                // **undo**$$
                // ```
                Scenario::new([paragraph([strong([text("undo")])])]).at(&[0], 4),
            ),
            (
                Command::Undo,
                // ```markdown
                // \*\*undo\*\*$$
                // ```
                Scenario::new([paragraph([text("**undo**")])]).at(&[0], 8)
                    .with_caret_affinity(Affinity::Upstream),
            ),
            (
                Command::Redo,
                // ```markdown
                // **undo**$$
                // ```
                Scenario::new([paragraph([strong([text("undo")])])]).at(&[0], 4),
            ),
        ])
    },
)]
#[case::backspace_after_inline_shortcut_moves_caret_into_formatted_text(
    // ```markdown
    // \*\*erase\*$$
    // ```
    Scenario::new([paragraph([text("**erase*")])]).at(&[0], 8)
        .with_caret_affinity(Affinity::Upstream),
    [
        (
            Command::InsertText("*".into()),
            // ```markdown
            // **erase**$$
            // ```
            Scenario::new([paragraph([strong([text("erase")])])]).at(&[0], 5),
        ),
        (
            Command::Backspace,
            // ```markdown
            // **eras$$**
            // ```
            Scenario::new([paragraph([strong([text("eras")])])]).at(&[0], 4)
                .with_caret_affinity(Affinity::Upstream),
        ),
        (
            Command::InsertText("z".into()),
            // ```markdown
            // **erasz$$**
            // ```
            Scenario::new([paragraph([strong([text("erasz")])])]).at(&[0], 5)
                .with_caret_affinity(Affinity::Upstream),
        ),
    ],
)]
fn scenario(#[case] input: Scenario, #[case] steps: impl IntoIterator<Item = (Command, Scenario)>) {
    run(input, steps);
}
