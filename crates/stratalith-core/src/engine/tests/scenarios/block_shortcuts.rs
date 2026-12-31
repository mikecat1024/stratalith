use super::*;

#[stratalith_macros::stratest]
#[case::third_backtick_starts_fenced_code_without_space_or_enter(
    // ```markdown
    // $$
    // ```
    Scenario::new([paragraph([])]),
    [
        (
            Command::InsertText("`".into()),
            // ```markdown
            // `$$
            // ```
            Scenario::new([paragraph([text("`")])])
                .at(&[0], 1)
                .with_caret_affinity(Affinity::Upstream),
        ),
        (
            Command::InsertText("`".into()),
            // ```markdown
            // ``$$
            // ```
            Scenario::new([paragraph([text("``")])])
                .at(&[0], 2)
                .with_caret_affinity(Affinity::Upstream),
        ),
        (
            Command::InsertText("`".into()),
            // ````markdown
            // ```
            // $$
            // ```
            // ````
            Scenario::new([block(
                BlockKind::CodeBlock(kind::CodeBlock{
                    language: None,
                    code: String::new(),
                }),
                [],
            )])
            .at(&[0], 0),
        ),
    ],
)]
#[case::triple_backticks_mid_paragraph_stay_literal(
    // ```markdown
    // $$
    // ```
    Scenario::new([paragraph([])]),
    // Literal text in the paragraph.
    // ````markdown
    // prefix ```$$
    // ````
    "prefix ```".chars().scan(String::new(), |prefix, key| {
        prefix.push(key);
        Some((
            Command::InsertText(key.into()),
            Scenario::new([paragraph([text(prefix.as_str())])])
                .at(&[0], prefix.chars().count())
                .with_caret_affinity(Affinity::Upstream),
        ))
    }),
)]
#[case::tilde_fence_stays_literal(
    // ```markdown
    // $$
    // ```
    Scenario::new([paragraph([])]),
    [
        (
            Command::InsertText("~".into()),
            // ```markdown
            // ~$$
            // ```
            Scenario::new([paragraph([text("~")])])
                .at(&[0], 1)
                .with_caret_affinity(Affinity::Upstream),
        ),
        (
            Command::InsertText("~".into()),
            // ```markdown
            // ~~$$
            // ```
            Scenario::new([paragraph([text("~~")])])
                .at(&[0], 2)
                .with_caret_affinity(Affinity::Upstream),
        ),
        (
            Command::InsertText("~".into()),
            // Literal text in the paragraph.
            // ```markdown
            // ~~~$$
            // ```
            Scenario::new([paragraph([text("~~~")])])
                .at(&[0], 3)
                .with_caret_affinity(Affinity::Upstream),
        ),
    ],
)]
#[case::asterisk_divider_stays_literal(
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
            Command::InsertText("*".into()),
            // ```markdown
            // **$$
            // ```
            Scenario::new([paragraph([text("**")])])
                .at(&[0], 2)
                .with_caret_affinity(Affinity::Upstream),
        ),
        (
            Command::InsertText("*".into()),
            // Literal text in the paragraph.
            // ```markdown
            // ***$$
            // ```
            Scenario::new([paragraph([text("***")])])
                .at(&[0], 3)
                .with_caret_affinity(Affinity::Upstream),
        ),
    ],
)]
#[case::greater_than_then_space_starts_quote(
    Scenario::new([paragraph([text(">")])])
        .at(&[0], 1)
        .with_caret_affinity(Affinity::Upstream),
    [(
        Command::InsertText(" ".into()),
        Scenario::new([block(kind::BlockQuote, [paragraph([])])]).at(&[0, 0], 0),
    )],
)]
#[case::quoted_text_in_one_insertion_keeps_the_body_and_caret(
    Scenario::new([paragraph([])]),
    [(
        Command::InsertText("> こんにちは".into()),
        Scenario::new([block(kind::BlockQuote, [paragraph([text("こんにちは")])])])
            .at(&[0, 0], 5)
            .with_caret_affinity(Affinity::Upstream),
    )],
)]
#[case::inserting_a_quote_prefix_before_existing_text_keeps_the_suffix(
    Scenario::new([paragraph([text("世界")])]).at(&[0], 0),
    [(
        Command::InsertText("> ".into()),
        Scenario::new([block(kind::BlockQuote, [paragraph([text("世界")])])]).at(&[0, 0], 0),
    )],
)]
#[case::an_earlier_literal_quote_prefix_is_not_reactivated(
    Scenario::new([paragraph([text("> literal")])]).at(&[0], 9),
    [(
        Command::InsertText(" ".into()),
        Scenario::new([paragraph([text("> literal ")])])
            .at(&[0], 10)
            .with_caret_affinity(Affinity::Upstream),
    )],
)]
// Notion applies typography to the displayed prefix. Both the displayed
// prefix and the ASCII input can trigger the structural shortcut.
#[case::smart_quote_then_space_starts_quote(
    // ```markdown
    // “$$
    // ```
    Scenario::new([paragraph([text("“")])])
        .at(&[0], 1)
        .with_caret_affinity(Affinity::Upstream),
    [(
        Command::InsertText(" ".into()),
        // ```markdown
        // > $$
        // ```
        Scenario::new([block(BlockKind::BlockQuote(kind::BlockQuote), [paragraph([])])]).at(&[0, 0], 0),
    )],
)]
#[case::straight_quote_then_space_starts_quote(
    // ```markdown
    // "$$
    // ```
    Scenario::new([paragraph([text("\"")])])
        .at(&[0], 1)
        .with_caret_affinity(Affinity::Upstream),
    [(
        Command::InsertText(" ".into()),
        // ```markdown
        // > $$
        // ```
        Scenario::new([block(BlockKind::BlockQuote(kind::BlockQuote), [paragraph([])])]).at(&[0, 0], 0),
    )],
)]
#[case::emdash_then_hyphen_creates_divider_and_opens_new_paragraph(
    // ```markdown
    // —$$
    // ```
    Scenario::new([paragraph([text("—")])])
        .at(&[0], 1)
        .with_caret_affinity(Affinity::Upstream),
    [(
        Command::InsertText("-".into()),
        // ```markdown
        // ---
        //
        // $$
        // ```
        Scenario::new([block(BlockKind::ThematicBreak(kind::ThematicBreak), []), paragraph([])]).at(&[1], 0),
    )],
)]
#[case::two_hyphens_then_third_create_divider_and_open_new_paragraph(
    // ```markdown
    // --$$
    // ```
    Scenario::new([paragraph([text("--")])])
        .at(&[0], 2)
        .with_caret_affinity(Affinity::Upstream),
    [(
        Command::InsertText("-".into()),
        // ```markdown
        // ---
        //
        // $$
        // ```
        Scenario::new([block(BlockKind::ThematicBreak(kind::ThematicBreak), []), paragraph([])]).at(&[1], 0),
    )],
)]
#[case::tilde_fence_stays_text(
    // Literal text in the paragraph.
    // ```markdown
    // ~~~$$
    // ```
    Scenario::new([paragraph([text("~~~")])])
        .at(&[0], 3)
        .with_caret_affinity(Affinity::Upstream),
    [(
        Command::Enter,
        // The first paragraph remains literal.
        // ```markdown
        // ~~~
        //
        // $$
        // ```
        Scenario::new([paragraph([text("~~~")]), paragraph([])]).at(&[1], 0),
    )],
)]
#[case::asterisk_divider_stays_text(
    // Literal text in the paragraph.
    // ```markdown
    // ***$$
    // ```
    Scenario::new([paragraph([text("***")])])
        .at(&[0], 3)
        .with_caret_affinity(Affinity::Upstream),
    [(
        Command::Enter,
        // The first paragraph remains literal.
        // ```markdown
        // ***
        //
        // $$
        // ```
        Scenario::new([paragraph([text("***")]), paragraph([])]).at(&[1], 0),
    )],
)]
#[case::equals_on_following_paragraph_does_not_make_setext_heading(
    // ```markdown
    // above
    //
    // ===$$
    // ```
    Scenario::new([paragraph([text("above")]), paragraph([text("===")])]).at(&[1], 3),
    [(
        Command::Enter,
        // ```markdown
        // above
        //
        // ===
        //
        // $$
        // ```
        Scenario::new([
            paragraph([text("above")]),
            paragraph([text("===")]),
            paragraph([]),
        ])
        .at(&[2], 0),
    )],
)]
#[case::hyphen_typed_after_divider_shortcut_goes_in_next_paragraph(
    // ```markdown
    // —$$
    // ```
    Scenario::new([paragraph([text("—")])])
        .at(&[0], 1)
        .with_caret_affinity(Affinity::Upstream),
    [
        (
            Command::InsertText("-".into()),
            // ```markdown
            // ---
            //
            // $$
            // ```
            Scenario::new([block(BlockKind::ThematicBreak(kind::ThematicBreak), []), paragraph([])]).at(&[1], 0),
        ),
        (
            Command::InsertText("-".into()),
            // ```markdown
            // ---
            //
            // -$$
            // ```
            Scenario::new([block(BlockKind::ThematicBreak(kind::ThematicBreak), []), paragraph([text("-")])])
                .at(&[1], 1)
                .with_caret_affinity(Affinity::Upstream),
        ),
    ],
)]
#[case::divider_on_following_paragraph_leaves_previous_paragraph_unchanged(
    // ```markdown
    // above
    //
    // —$$
    // ```
    Scenario::new([paragraph([text("above")]), paragraph([text("—")])]).at(&[1], 1),
    [(
        Command::InsertText("-".into()),
        // ```markdown
        // above
        //
        // ---
        //
        // $$
        // ```
        Scenario::new([
            paragraph([text("above")]),
            block(BlockKind::ThematicBreak(kind::ThematicBreak), []),
            paragraph([]),
        ])
        .at(&[2], 0),
    )],
)]
#[case::third_backtick_replaces_last_ordered_item_with_code_after_list(
    // ```markdown
    // 1. first
    // 2. second
    // 3. ``$$
    // ```
    Scenario::new([block(
        BlockKind::List(kind::List{
            kind: ListKind::Ordered { start: 1 },
            tight: true,
        }),
        [
            block(BlockKind::ListItem(kind::ListItem), [paragraph([text("first")])]),
            block(BlockKind::ListItem(kind::ListItem), [paragraph([text("second")])]),
            block(BlockKind::ListItem(kind::ListItem), [paragraph([text("``")])]),
        ],
    )])
    .at(&[0, 2, 0], 2),
    [(
        Command::InsertText("`".into()),
        // ````markdown
        // 1. first
        // 2. second
        //
        // ```
        // $$
        // ```
        // ````
        Scenario::new([
            block(
                BlockKind::List(kind::List{
                    kind: ListKind::Ordered { start: 1 },
                    tight: true,
                }),
                [
                    block(BlockKind::ListItem(kind::ListItem), [paragraph([text("first")])]),
                    block(BlockKind::ListItem(kind::ListItem), [paragraph([text("second")])]),
                ],
            ),
            block(
                BlockKind::CodeBlock(kind::CodeBlock{
                    language: None,
                    code: String::new(),
                }),
                [],
            ),
        ])
        .at(&[1], 0),
    )],
)]
// Inline formatting shortcuts and literal input.
// https://www.notion.com/help/keyboard-shortcuts#markdown-style
fn scenario(#[case] input: Scenario, #[case] steps: impl IntoIterator<Item = (Command, Scenario)>) {
    run(input, steps);
}
