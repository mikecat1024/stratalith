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
