use super::*;

#[stratalith_macros::stratest]
#[case::hyphen_space_starts_bulleted_list(
    // ```markdown
    // $$
    // ```
    Scenario::new([paragraph([])]),
    [
        (
            Command::InsertText("-".into()),
            // ```markdown
            // -$$
            // ```
            Scenario::new([paragraph([text("-")])])
                .at(&[0], 1)
                .with_caret_affinity(Affinity::Upstream),
        ),
        (
            Command::InsertText(" ".into()),
            // ```markdown
            // - $$
            // ```
            Scenario::new([block(
                BlockKind::List(kind::List{
                    kind: ListKind::Bullet,
                    tight: true,
                }),
                [block(BlockKind::ListItem(kind::ListItem), [paragraph([])])],
            )])
            .at(&[0, 0, 0], 0),
        ),
    ],
)]
#[case::asterisk_space_starts_bulleted_list(
    // ```markdown
    // $$
    // ```
    Scenario::new([paragraph([])]),
    [
        (
            Command::InsertText("*".into()),
            // ```markdown
            // *$$
            // ```
            Scenario::new([paragraph([text("*")])])
                .at(&[0], 1)
                .with_caret_affinity(Affinity::Upstream),
        ),
        (
            Command::InsertText(" ".into()),
            // ```markdown
            // - $$
            // ```
            Scenario::new([block(
                BlockKind::List(kind::List{
                    kind: ListKind::Bullet,
                    tight: true,
                }),
                [block(BlockKind::ListItem(kind::ListItem), [paragraph([])])],
            )])
            .at(&[0, 0, 0], 0),
        ),
    ],
)]
#[case::plus_space_starts_bulleted_list(
    // ```markdown
    // $$
    // ```
    Scenario::new([paragraph([])]),
    [
        (
            Command::InsertText("+".into()),
            // ```markdown
            // +$$
            // ```
            Scenario::new([paragraph([text("+")])])
                .at(&[0], 1)
                .with_caret_affinity(Affinity::Upstream),
        ),
        (
            Command::InsertText(" ".into()),
            // ```markdown
            // - $$
            // ```
            Scenario::new([block(
                BlockKind::List(kind::List{
                    kind: ListKind::Bullet,
                    tight: true,
                }),
                [block(BlockKind::ListItem(kind::ListItem), [paragraph([])])],
            )])
            .at(&[0, 0, 0], 0),
        ),
    ],
)]
#[case::one_period_space_starts_numbered_list(
    // ```markdown
    // $$
    // ```
    Scenario::new([paragraph([])]),
    [
        (
            Command::InsertText("1".into()),
            // ```markdown
            // 1$$
            // ```
            Scenario::new([paragraph([text("1")])])
                .at(&[0], 1)
                .with_caret_affinity(Affinity::Upstream),
        ),
        (
            Command::InsertText(".".into()),
            // ```markdown
            // 1.$$
            // ```
            Scenario::new([paragraph([text("1.")])])
                .at(&[0], 2)
                .with_caret_affinity(Affinity::Upstream),
        ),
        (
            Command::InsertText(" ".into()),
            // ```markdown
            // 1. $$
            // ```
            Scenario::new([block(
                BlockKind::List(kind::List{
                    kind: ListKind::Ordered { start: 1 },
                    tight: true,
                }),
                [block(BlockKind::ListItem(kind::ListItem), [paragraph([])])],
            )])
            .at(&[0, 0, 0], 0),
        ),
    ],
)]
#[case::three_period_space_starts_numbered_list_at_three(
    // ```markdown
    // $$
    // ```
    Scenario::new([paragraph([])]),
    [
        (
            Command::InsertText("3".into()),
            // ```markdown
            // 3$$
            // ```
            Scenario::new([paragraph([text("3")])])
                .at(&[0], 1)
                .with_caret_affinity(Affinity::Upstream),
        ),
        (
            Command::InsertText(".".into()),
            // ```markdown
            // 3.$$
            // ```
            Scenario::new([paragraph([text("3.")])])
                .at(&[0], 2)
                .with_caret_affinity(Affinity::Upstream),
        ),
        (
            Command::InsertText(" ".into()),
            // ```markdown
            // 3. $$
            // ```
            Scenario::new([block(
                BlockKind::List(kind::List{
                    kind: ListKind::Ordered { start: 3 },
                    tight: true,
                }),
                [block(BlockKind::ListItem(kind::ListItem), [paragraph([])])],
            )])
            .at(&[0, 0, 0], 0),
        ),
    ],
)]
#[case::zero_period_space_starts_numbered_list_at_zero(
    // ```markdown
    // $$
    // ```
    Scenario::new([paragraph([])]),
    [
        (
            Command::InsertText("0".into()),
            // ```markdown
            // 0$$
            // ```
            Scenario::new([paragraph([text("0")])])
                .at(&[0], 1)
                .with_caret_affinity(Affinity::Upstream),
        ),
        (
            Command::InsertText(".".into()),
            // ```markdown
            // 0.$$
            // ```
            Scenario::new([paragraph([text("0.")])])
                .at(&[0], 2)
                .with_caret_affinity(Affinity::Upstream),
        ),
        (
            Command::InsertText(" ".into()),
            // ```markdown
            // 0. $$
            // ```
            Scenario::new([block(
                BlockKind::List(kind::List{
                    kind: ListKind::Ordered { start: 0 },
                    tight: true,
                }),
                [block(BlockKind::ListItem(kind::ListItem), [paragraph([])])],
            )])
            .at(&[0, 0, 0], 0),
        ),
    ],
)]
#[case::one_parenthesis_space_starts_numbered_list(
    // ```markdown
    // $$
    // ```
    Scenario::new([paragraph([])]),
    [
        (
            Command::InsertText("1".into()),
            // ```markdown
            // 1$$
            // ```
            Scenario::new([paragraph([text("1")])])
                .at(&[0], 1)
                .with_caret_affinity(Affinity::Upstream),
        ),
        (
            Command::InsertText(")".into()),
            // ```markdown
            // 1)$$
            // ```
            Scenario::new([paragraph([text("1)")])])
                .at(&[0], 2)
                .with_caret_affinity(Affinity::Upstream),
        ),
        (
            Command::InsertText(" ".into()),
            // ```markdown
            // 1. $$
            // ```
            Scenario::new([block(
                BlockKind::List(kind::List{
                    kind: ListKind::Ordered { start: 1 },
                    tight: true,
                }),
                [block(BlockKind::ListItem(kind::ListItem), [paragraph([])])],
            )])
            .at(&[0, 0, 0], 0),
        ),
    ],
)]
#[case::nine_digit_ordered_marker_starts_list_at_that_number(
    // ```markdown
    // $$
    // ```
    Scenario::new([paragraph([])]),
    "123456789."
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
            // 123456789. $$
            // ```
            Scenario::new([block(
                BlockKind::List(kind::List{
                    kind: ListKind::Ordered { start: 123_456_789 },
                    tight: true,
                }),
                [block(BlockKind::ListItem(kind::ListItem), [paragraph([])])],
            )])
            .at(&[0, 0, 0], 0),
        )]),
)]
#[case::bulleted_item_keeps_suffix(
    // ```markdown
    // -$$body
    // ```
    Scenario::new([paragraph([text("-body")])]).at(&[0], 1),
    [(
        Command::InsertText(" ".into()),
        // ```markdown
        // - $$body
        // ```
        Scenario::new([block(
            BlockKind::List(kind::List{
                kind: ListKind::Bullet,
                tight: true,
            }),
            [block(BlockKind::ListItem(kind::ListItem), [paragraph([text("body")])])],
        )])
        .at(&[0, 0, 0], 0),
    )],
)]
#[case::nonconsecutive_number_below_numbered_list_stays_literal(
    // ```markdown
    // 1. first
    //
    // 3.$$
    // ```
    Scenario::new([
        block(
            BlockKind::List(kind::List{
                kind: ListKind::Ordered { start: 1 },
                tight: true,
            }),
            [block(BlockKind::ListItem(kind::ListItem), [paragraph([text("first")])])],
        ),
        paragraph([text("3.")]),
    ])
    .at(&[1], 2),
    [(
        Command::InsertText(" ".into()),
        // The second block stays a literal paragraph.
        // ```markdown
        // 1. first
        //
        // 3. $$
        // ```
        Scenario::new([
            block(
                BlockKind::List(kind::List{
                    kind: ListKind::Ordered { start: 1 },
                    tight: true,
                }),
                [block(BlockKind::ListItem(kind::ListItem), [paragraph([text("first")])])],
            ),
            paragraph([text("3. ")]),
        ])
        .at(&[1], 3)
        .with_caret_affinity(Affinity::Upstream),
    )],
)]
#[case::consecutive_number_continues_numbered_list(
    // ```markdown
    // 1. first
    //
    // 2.$$
    // ```
    Scenario::new([
        block(
            BlockKind::List(kind::List{
                kind: ListKind::Ordered { start: 1 },
                tight: true,
            }),
            [block(BlockKind::ListItem(kind::ListItem), [paragraph([text("first")])])],
        ),
        paragraph([text("2.")]),
    ])
    .at(&[1], 2),
    [(
        Command::InsertText(" ".into()),
        // ```markdown
        // 1. first
        // 2. $$
        // ```
        Scenario::new([block(
            BlockKind::List(kind::List{
                kind: ListKind::Ordered { start: 1 },
                tight: true,
            }),
            [
                block(BlockKind::ListItem(kind::ListItem), [paragraph([text("first")])]),
                block(BlockKind::ListItem(kind::ListItem), [paragraph([])]),
            ],
        )])
        .at(&[0, 1, 0], 0),
    )],
)]
#[case::another_bullet_marker_continues_bulleted_list(
    // ```markdown
    // - first
    //
    // *$$
    // ```
    Scenario::new([
        block(
            BlockKind::List(kind::List{
                kind: ListKind::Bullet,
                tight: true,
            }),
            [block(BlockKind::ListItem(kind::ListItem), [paragraph([text("first")])])],
        ),
        paragraph([text("*")]),
    ])
    .at(&[1], 1),
    [(
        Command::InsertText(" ".into()),
        // ```markdown
        // - first
        // - $$
        // ```
        Scenario::new([block(
            BlockKind::List(kind::List{
                kind: ListKind::Bullet,
                tight: true,
            }),
            [
                block(BlockKind::ListItem(kind::ListItem), [paragraph([text("first")])]),
                block(BlockKind::ListItem(kind::ListItem), [paragraph([])]),
            ],
        )])
        .at(&[0, 1, 0], 0),
    )],
)]
fn scenario(#[case] input: Scenario, #[case] steps: impl IntoIterator<Item = (Command, Scenario)>) {
    run(input, steps);
}
