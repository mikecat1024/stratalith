use super::*;

#[stratalith_macros::stratest]
#[case::url_links_selected_label_then_types_after_link(
    Scenario::new([paragraph([text("labelme")])]).select(&[0], 0..7),
    [
        (
            Command::InsertText(WEB_URL.into()),
            Scenario::new([paragraph([web_link([text("labelme")])])]).at(&[0], 7),
        ),
        (
            Command::InsertText("!".into()),
            Scenario::new([paragraph([web_link([text("labelme")]), text("!")])])
                .at(&[0], 8)
                .with_caret_affinity(Affinity::Upstream),
        ),
    ],
)]
#[case::url_links_selected_formatted_text_and_preserves_neighbors(
    Scenario::new([
        paragraph([text("A😀"), strong([text("BC")]), text("D")]),
        paragraph([text("end")]),
    ])
    .select(&[0], 1..3),
    [
        (
            Command::InsertText(WEB_URL.into()),
            Scenario::new([
                paragraph([
                    text("A"),
                    web_link([text("😀"), strong([text("B")])]),
                    strong([text("C")]),
                    text("D"),
                ]),
                paragraph([text("end")]),
            ])
            .at(&[0], 3),
        ),
        (
            Command::Undo,
            Scenario::new([
                paragraph([text("A😀"), strong([text("BC")]), text("D")]),
                paragraph([text("end")]),
            ])
            .select(&[0], 1..3),
        ),
        (
            Command::Redo,
            Scenario::new([
                paragraph([
                    text("A"),
                    web_link([text("😀"), strong([text("B")])]),
                    strong([text("C")]),
                    text("D"),
                ]),
                paragraph([text("end")]),
            ])
            .at(&[0], 3),
        ),
    ],
)]
#[case::url_at_caret_is_text(
    Scenario::new([paragraph([])]).at(&[0], 0),
    [(
        Command::InsertText(WEB_URL.into()),
        Scenario::new([paragraph([text(WEB_URL)])])
            .at(&[0], WEB_URL.len())
            .with_caret_affinity(Affinity::Upstream),
    )],
)]
#[case::url_in_a_sentence_replaces_label_as_text(
    Scenario::new([paragraph([text("labelme")])]).select(&[0], 0..7),
    [(
        Command::InsertText("https://example.com/ path".into()),
        Scenario::new([paragraph([text("https://example.com/ path")])])
            .at(&[0], 25)
            .with_caret_affinity(Affinity::Upstream),
    )],
)]
#[case::url_replaces_selected_code_as_text(
    Scenario::new([rust_code("labelme")]).select(&[0], 0..7),
    [(
        Command::InsertText(WEB_URL.into()),
        Scenario::new([rust_code(WEB_URL)])
            .at(&[0], WEB_URL.len())
            .with_caret_affinity(Affinity::Upstream),
    )],
)]
fn scenario(#[case] input: Scenario, #[case] steps: impl IntoIterator<Item = (Command, Scenario)>) {
    run(input, steps);
}
