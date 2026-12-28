use super::*;

#[stratalith_macros::stratest]
#[case::hash_space_starts_heading_one(
    // ```markdown
    // $$
    // ```
    Scenario::new([paragraph([])]),
    [
        (
            Command::InsertText("#".into()),
            // ```markdown
            // #$$
            // ```
            Scenario::new([paragraph([text("#")])])
                .at(&[0], 1)
                .with_caret_affinity(Affinity::Upstream),
        ),
        (
            Command::InsertText(" ".into()),
            // ```markdown
            // # $$
            // ```
            Scenario::new([text_block(
                BlockKind::Heading(kind::Heading{
                    level: HeadingLevel::H1,
                }),
                [],
            )])
            .at(&[0], 0),
        ),
    ],
)]
#[case::two_hashes_space_starts_heading_two(
    // ```markdown
    // $$
    // ```
    Scenario::new([paragraph([])]),
    [
        (
            Command::InsertText("#".into()),
            // ```markdown
            // #$$
            // ```
            Scenario::new([paragraph([text("#")])])
                .at(&[0], 1)
                .with_caret_affinity(Affinity::Upstream),
        ),
        (
            Command::InsertText("#".into()),
            // ```markdown
            // ##$$
            // ```
            Scenario::new([paragraph([text("##")])])
                .at(&[0], 2)
                .with_caret_affinity(Affinity::Upstream),
        ),
        (
            Command::InsertText(" ".into()),
            // ```markdown
            // ## $$
            // ```
            Scenario::new([text_block(
                BlockKind::Heading(kind::Heading{
                    level: HeadingLevel::H2,
                }),
                [],
            )])
            .at(&[0], 0),
        ),
    ],
)]
#[case::three_hashes_space_starts_heading_three(
    // ```markdown
    // $$
    // ```
    Scenario::new([paragraph([])]),
    [
        (
            Command::InsertText("#".into()),
            // ```markdown
            // #$$
            // ```
            Scenario::new([paragraph([text("#")])])
                .at(&[0], 1)
                .with_caret_affinity(Affinity::Upstream),
        ),
        (
            Command::InsertText("#".into()),
            // ```markdown
            // ##$$
            // ```
            Scenario::new([paragraph([text("##")])])
                .at(&[0], 2)
                .with_caret_affinity(Affinity::Upstream),
        ),
        (
            Command::InsertText("#".into()),
            // ```markdown
            // ###$$
            // ```
            Scenario::new([paragraph([text("###")])])
                .at(&[0], 3)
                .with_caret_affinity(Affinity::Upstream),
        ),
        (
            Command::InsertText(" ".into()),
            // ```markdown
            // ### $$
            // ```
            Scenario::new([text_block(
                BlockKind::Heading(kind::Heading{
                    level: HeadingLevel::H3,
                }),
                [],
            )])
            .at(&[0], 0),
        ),
    ],
)]
#[case::four_hashes_space_starts_heading_four(
    // ```markdown
    // $$
    // ```
    Scenario::new([paragraph([])]),
    "####"
        .chars()
        .scan(String::new(), |prefix, key| {
            prefix.push(key);
            Some((
                Command::InsertText(key.into()),
                Scenario::new([paragraph([text(prefix.as_str())])])
                    .at(&[0], prefix.chars().count())
                    .with_caret_affinity(Affinity::Upstream),
            ))
        })
        .chain([(
            Command::InsertText(" ".into()),
            // ```markdown
            // #### $$
            // ```
            Scenario::new([text_block(
                BlockKind::Heading(kind::Heading{
                    level: HeadingLevel::H4,
                }),
                [],
            )])
            .at(&[0], 0),
        )]),
)]
#[case::five_hashes_space_keeps_text(
    // ```markdown
    // $$
    // ```
    Scenario::new([paragraph([])]),
    // Literal text in the paragraph.
    // ```markdown
    // ##### $$
    // ```
    "##### ".chars().scan(String::new(), |prefix, key| {
        prefix.push(key);
        Some((
            Command::InsertText(key.into()),
            Scenario::new([paragraph([text(prefix.as_str())])])
                .at(&[0], prefix.chars().count())
                .with_caret_affinity(Affinity::Upstream),
        ))
    }),
)]
#[case::six_hashes_space_keeps_text(
    // ```markdown
    // $$
    // ```
    Scenario::new([paragraph([])]),
    // Literal text in the paragraph.
    // ```markdown
    // ###### $$
    // ```
    "###### ".chars().scan(String::new(), |prefix, key| {
        prefix.push(key);
        Some((
            Command::InsertText(key.into()),
            Scenario::new([paragraph([text(prefix.as_str())])])
                .at(&[0], prefix.chars().count())
                .with_caret_affinity(Affinity::Upstream),
        ))
    }),
)]
#[case::seven_hashes_space_keeps_text(
    // ```markdown
    // $$
    // ```
    Scenario::new([paragraph([])]),
    // Literal text in the paragraph.
    // ```markdown
    // ####### $$
    // ```
    "####### ".chars().scan(String::new(), |prefix, key| {
        prefix.push(key);
        Some((
            Command::InsertText(key.into()),
            Scenario::new([paragraph([text(prefix.as_str())])])
                .at(&[0], prefix.chars().count())
                .with_caret_affinity(Affinity::Upstream),
        ))
    }),
)]
#[case::heading_consumes_leading_space(
    // ```markdown
    // $$
    // ```
    Scenario::new([paragraph([])]),
    [
        (
            Command::InsertText(" ".into()),
            // ```markdown
            //  $$
            // ```
            Scenario::new([paragraph([text(" ")])])
                .at(&[0], 1)
                .with_caret_affinity(Affinity::Upstream),
        ),
        (
            Command::InsertText("#".into()),
            // ```markdown
            //  #$$
            // ```
            Scenario::new([paragraph([text(" #")])])
                .at(&[0], 2)
                .with_caret_affinity(Affinity::Upstream),
        ),
        (
            Command::InsertText(" ".into()),
            // ```markdown
            // # $$
            // ```
            Scenario::new([text_block(
                BlockKind::Heading(kind::Heading{
                    level: HeadingLevel::H1,
                }),
                [],
            )])
            .at(&[0], 0),
        ),
    ],
)]
#[case::hash_space_mid_paragraph_stays_literal(
    // ```markdown
    // $$
    // ```
    Scenario::new([paragraph([])]),
    // Literal text in the paragraph.
    // ```markdown
    // prefix # $$
    // ```
    "prefix # ".chars().scan(String::new(), |prefix, key| {
        prefix.push(key);
        Some((
            Command::InsertText(key.into()),
            Scenario::new([paragraph([text(prefix.as_str())])])
                .at(&[0], prefix.chars().count())
                .with_caret_affinity(Affinity::Upstream),
        ))
    }),
)]
#[case::hash_without_space_stays_text(
    // ```markdown
    // #$$
    // ```
    Scenario::new([paragraph([text("#")])])
        .at(&[0], 1)
        .with_caret_affinity(Affinity::Upstream),
    [(
        Command::Enter,
        // The first paragraph remains literal.
        // ```markdown
        // #
        //
        // $$
        // ```
        Scenario::new([paragraph([text("#")]), paragraph([])]).at(&[1], 0),
    )],
)]
#[case::complete_heading_marker_in_one_insertion_starts_heading(
    // ```markdown
    // $$
    // ```
    Scenario::new([paragraph([])]),
    [(
        Command::InsertText("# ".into()),
        // ```markdown
        // # $$
        // ```
        Scenario::new([text_block(
            BlockKind::Heading(kind::Heading{
                level: HeadingLevel::H1,
            }),
            [],
        )])
        .at(&[0], 0),
    )],
)]
#[case::undo_and_redo_heading_shortcut_keep_the_trigger_space(
    // ```markdown
    // #$$
    // ```
    Scenario::new([paragraph([text("#")])])
        .at(&[0], 1)
        .with_caret_affinity(Affinity::Upstream),
    [
        (
            Command::InsertText(" ".into()),
            // ```markdown
            // # $$
            // ```
            Scenario::new([text_block(
                BlockKind::Heading(kind::Heading{
                    level: HeadingLevel::H1,
                }),
                [],
            )])
            .at(&[0], 0),
        ),
        (
            Command::Undo,
            // Undo restores the literal marker and space.
            // ```markdown
            // # $$
            // ```
            Scenario::new([paragraph([text("# ")])])
                .at(&[0], 2)
                .with_caret_affinity(Affinity::Upstream),
        ),
        (
            Command::Undo,
            // ```markdown
            // #$$
            // ```
            Scenario::new([paragraph([text("#")])])
                .at(&[0], 1)
                .with_caret_affinity(Affinity::Upstream),
        ),
        (
            Command::Redo,
            // ```markdown
            // # $$
            // ```
            Scenario::new([paragraph([text("# ")])])
                .at(&[0], 2)
                .with_caret_affinity(Affinity::Upstream),
        ),
        (
            Command::Redo,
            // ```markdown
            // # $$
            // ```
            Scenario::new([text_block(
                BlockKind::Heading(kind::Heading{
                    level: HeadingLevel::H1,
                }),
                [],
            )])
            .at(&[0], 0),
        ),
    ],
)]
#[case::heading_keeps_suffix(
    // ```markdown
    // #$$body
    // ```
    Scenario::new([paragraph([text("#body")])]).at(&[0], 1),
    [(
        Command::InsertText(" ".into()),
        // ```markdown
        // # $$body
        // ```
        Scenario::new([text_block(
            BlockKind::Heading(kind::Heading{
                level: HeadingLevel::H1,
            }),
            [text("body")],
        )])
        .at(&[0], 0),
    )],
)]
#[case::space_replaces_selection_then_converts_heading_marker(
    // ```markdown
    // #[|remove|]body
    // ```
    Scenario::new([paragraph([text("#removebody")])]).select(&[0], 1..7),
    [(
        Command::InsertText(" ".into()),
        // ```markdown
        // # $$body
        // ```
        Scenario::new([text_block(
            BlockKind::Heading(kind::Heading{
                level: HeadingLevel::H1,
            }),
            [text("body")],
        )])
        .at(&[0], 0),
    )],
)]
#[case::hash_space_after_hard_break_stays_literal(
    // ```markdown
    // prefix\
    // #$$
    // ```
    Scenario::new([paragraph([
        text("prefix"),
        inline(InlineKind::HardBreak(kind::HardBreak), []),
        text("#"),
    ])])
    .at(&[0], 8),
    [(
        Command::InsertText(" ".into()),
        // The hash and space stay in the original paragraph.
        // ```markdown
        // prefix\
        // # $$
        // ```
        Scenario::new([paragraph([
            text("prefix"),
            inline(InlineKind::HardBreak(kind::HardBreak), []),
            text("# "),
        ])])
        .at(&[0], 9)
        .with_caret_affinity(Affinity::Upstream),
    )],
)]
fn scenario(#[case] input: Scenario, #[case] steps: impl IntoIterator<Item = (Command, Scenario)>) {
    run(input, steps);
}
