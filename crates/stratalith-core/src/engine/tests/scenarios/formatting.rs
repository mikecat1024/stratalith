use super::*;
use stratalith_document::InlineFormat;

fn code(value: &str) -> NodeBuilder<'static, InlineKind> {
    inline(kind::Code(value.into()), [])
}

fn bold() -> Command {
    Command::ToggleFormat(InlineFormat::Strong)
}

#[stratalith_macros::stratest]
#[case::partial_emoji_text_and_undo(
    Scenario::new([paragraph([text("前🌊景色")])]).select(&[0], 1..3),
    [
        (bold(), Scenario::new([paragraph([text("前"), strong([text("🌊景")]), text("色")])]).select(&[0], 1..3)),
        (Command::Undo, Scenario::new([paragraph([text("前🌊景色")])]).select(&[0], 1..3)),
        (Command::Redo, Scenario::new([paragraph([text("前"), strong([text("🌊景")]), text("色")])]).select(&[0], 1..3)),
    ],
)]
#[case::mixed_bold_becomes_one_mark(
    Scenario::new([paragraph([strong([text("abc")]), text("d")])]).select(&[0], 2..4),
    [(bold(), Scenario::new([paragraph([strong([text("abcd")])])]).select(&[0], 2..4))],
)]
#[case::remove_from_the_middle_of_a_link_label(
    Scenario::new([paragraph([web_link([strong([text("abc")])])])]).select(&[0], 1..2),
    [(bold(), Scenario::new([paragraph([web_link([strong([text("a")]), text("b"), strong([text("c")])])])]).select(&[0], 1..2))],
)]
#[case::add_and_remove_an_inner_style_within_inline_code(
    Scenario::new([paragraph([code("abc")])]).select(&[0], 1..2),
    [
        (bold(), Scenario::new([paragraph([code("a"), strong([code("b")]), code("c")])]).select(&[0], 1..2)),
        (bold(), Scenario::new([paragraph([code("abc")])]).select(&[0], 1..2)),
    ],
)]
#[case::italic_preserves_the_link_and_bold_text(
    Scenario::new([paragraph([strong([text("xyz")]), web_link([text("link")])])]).select(&[0], 1..6),
    [(Command::ToggleFormat(InlineFormat::Emphasis),
        Scenario::new([paragraph([strong([text("x"), emphasis([text("yz")])]), web_link([emphasis([text("lin")]), text("k")])])]).select(&[0], 1..6))],
)]
#[case::code_fences_coalesce_and_split_again(
    Scenario::new([paragraph([code("ab"), text("cd")])]).select(&[0], 1..3),
    [
        (Command::ToggleFormat(InlineFormat::Code), Scenario::new([paragraph([code("abc"), text("d")])]).select(&[0], 1..3)),
        (Command::ToggleFormat(InlineFormat::Code), Scenario::new([paragraph([code("a"), text("bcd")])]).select(&[0], 1..3)),
    ],
)]
#[case::leave_inline_objects_intact(
    Scenario::new([paragraph([text("a"), inline(kind::HardBreak, []), text("b")])]).select(&[0], 0..3),
    [(bold(), Scenario::new([paragraph([text("a"), inline(kind::HardBreak, []), text("b")])]).select(&[0], 0..3))],
)]
fn toggle(#[case] input: Scenario, #[case] steps: impl IntoIterator<Item = (Command, Scenario)>) {
    run(input, steps);
}

fn titled_link(url: &str) -> NodeBuilder<'static, InlineKind> {
    inline(
        kind::Link {
            url: url.into(),
            title: Some("Source".into()),
        },
        [strong([text("地図")]), text("を開く")],
    )
}

fn link() -> Command {
    Command::SetLink(Some(WEB_URL.into()))
}

#[stratalith_macros::stratest]
#[case::link_and_unlink_formatted_text(
    Scenario::new([paragraph([text("前🌊"), strong([text("景色")]), text("後")])]).select(&[0], 1..4),
    [
        (link(), Scenario::new([paragraph([text("前"), web_link([text("🌊"), strong([text("景色")])]), text("後")])]).select(&[0], 1..4)),
        (Command::SetLink(None), Scenario::new([paragraph([text("前🌊"), strong([text("景色")]), text("後")])]).select(&[0], 1..4)),
        (Command::Undo, Scenario::new([paragraph([text("前"), web_link([text("🌊"), strong([text("景色")])]), text("後")])]).select(&[0], 1..4)),
        (Command::Redo, Scenario::new([paragraph([text("前🌊"), strong([text("景色")]), text("後")])]).select(&[0], 1..4)),
    ],
)]
#[case::change_destination_from_part_of_label(
    Scenario::new([paragraph([titled_link("old.md")])]).select(&[0], 1..3),
    [
        (link(), Scenario::new([paragraph([titled_link(WEB_URL)])]).select(&[0], 1..3)),
        (Command::Undo, Scenario::new([paragraph([titled_link("old.md")])]).select(&[0], 1..3)),
        (Command::SetLink(None), Scenario::new([paragraph([strong([text("地図")]), text("を開く")])]).select(&[0], 1..3)),
    ],
)]
#[case::target_the_second_of_adjacent_links(
    Scenario::new([paragraph([web_link([text("a")]), titled_link("other")])]).select(&[0], 1..6),
    [(link(),Scenario::new([paragraph([web_link([text("a")]), titled_link(WEB_URL)])]).select(&[0], 1..6))],
)]
#[case::mixed_range_never_replaces_a_label(
    Scenario::new([paragraph([text("a"), web_link([text("bc")])])]).select(&[0], 0..2),
    [
        (link(), Scenario::new([paragraph([text("a"), web_link([text("bc")])])]).select(&[0], 0..2)),
        (Command::SetLink(None), Scenario::new([paragraph([text("a"), web_link([text("bc")])])]).select(&[0], 0..2)),
    ],
)]
#[case::selection_crossing_two_links(
    Scenario::new([paragraph([web_link([text("a")]), titled_link("other")])]).select(&[0], 0..3),
    [
        (link(), Scenario::new([paragraph([web_link([text("a")]), titled_link("other")])]).select(&[0], 0..3)),
        (Command::SetLink(None), Scenario::new([paragraph([web_link([text("a")]), titled_link("other")])]).select(&[0], 0..3)),
    ],
)]
#[case::same_destination(
    Scenario::new([paragraph([web_link([text("label")])])]).select(&[0], 0..5),
    [(link(), Scenario::new([paragraph([web_link([text("label")])])]).select(&[0], 0..5))],
)]
#[case::preserve_enclosed_link(
    Scenario::new([paragraph([text("a"), web_link([text("b")]), text("c")])]).select(&[0], 0..3),
    [(link(), Scenario::new([paragraph([text("a"), web_link([text("b")]), text("c")])]).select(&[0], 0..3))],
)]
#[case::no_destination_or_invalid_url(
    Scenario::new([paragraph([text("label")])]).select(&[0], 0..5),
    [
        (Command::SetLink(None), Scenario::new([paragraph([text("label")])]).select(&[0], 0..5)),
        (Command::SetLink(Some("data:text/plain,unsafe".into())), Scenario::new([paragraph([text("label")])]).select(&[0], 0..5)),
    ],
)]
fn edit_links(
    #[case] input: Scenario,
    #[case] steps: impl IntoIterator<Item = (Command, Scenario)>,
) {
    run(input, steps);
}
