// Compile the native editor in this test binary so the scenarios use its real callbacks.
#[allow(dead_code)]
mod editor {
    include!("../src/main.rs");

    pub(super) fn run_contracts() {
        Application::new().run(|cx| {
            use std::hash::{BuildHasher, RandomState};
            let directory = std::env::temp_dir().join(format!(
                "stratalith-test-{:x}",
                RandomState::new().hash_one("gpui")
            ));
            type Scenario = fn(&mut Editor, &mut Window, &mut Context<Editor>);
            for (name, scenario) in [
                ("paste", backward_selection_paste as Scenario),
                ("code-clipboard", code_clipboard),
                ("grapheme-navigation", grapheme_navigation),
                ("line-navigation", line_navigation),
                ("heading", heading_shortcut),
                ("autosave", autosave_edits),
                ("autosave", check_reopened_draft),
            ] {
                let draft = directory.join(name);
                let options = WindowOptions {
                    show: false,
                    focus: false,
                    ..WindowOptions::default()
                };
                let handle = cx
                    .open_window(options, |window, cx| {
                        cx.new(|cx| Editor::new(save::Draft::open(&draft), window, cx))
                    })
                    .unwrap();
                handle
                    .update(cx, |view, window, cx| {
                        scenario(view, window, cx);
                        view.draft.take();
                        window.remove_window();
                    })
                    .unwrap();
            }
            down_arrow_enters_nested_ordered_item_before_redraw(cx);
            std::fs::remove_dir_all(directory).unwrap();
            println!("GPUI editing and draft recovery scenarios passed");
            cx.quit();
        });
    }

    fn down_arrow_enters_nested_ordered_item_before_redraw(cx: &mut App) {
        use stratalith::builder::{block, text};

        let list = kind::List {
            kind: ListKind::Ordered { start: 1 },
            tight: true,
        };
        let mut parent = None;
        let mut child = None;
        let doc = document([block(
            list.clone(),
            [block(
                kind::ListItem,
                [
                    paragraph([text("x")]).capture(&mut parent),
                    block(
                        list,
                        [block(kind::ListItem, [paragraph([]).capture(&mut child)])],
                    ),
                ],
            )],
        )])
        .unwrap();
        let parent = parent.unwrap();
        let caret = BlockSpan::caret(TextBlockPosition {
            block: parent,
            offset: 1,
            affinity: Affinity::Upstream,
        });
        let engine = EditorEngine::new(doc, caret).unwrap();
        let options = WindowOptions {
            show: false,
            focus: false,
            ..WindowOptions::default()
        };
        let handle = cx
            .open_window(options, |window, cx| {
                cx.new(|cx| {
                    Editor::with_session(
                        EditingSession::Local(engine),
                        None,
                        String::new(),
                        window,
                        cx,
                    )
                })
            })
            .unwrap();
        cx.update_window(handle.into(), |_, window, cx| {
            window.draw(cx).clear();
        })
        .unwrap();

        let focus = handle
            .update(cx, |view, window, cx| {
                press(view, "backspace", window, cx);
                assert!(view.rows[0].text.is_empty());
                assert_eq!(
                    view.engine.view().selection_positions().focus().block,
                    parent
                );

                press(view, "down", window, cx);

                let focus = view.engine.view().selection_positions().focus();
                window.remove_window();
                focus
            })
            .unwrap();

        assert_eq!(
            focus.block,
            child.unwrap(),
            "Down should move from the empty parent to the nested item before redraw"
        );
    }

    #[cfg(feature = "sync")]
    pub(super) fn exchange_with_browser(address: String) {
        use std::time::Duration;
        Application::new().run(move |cx| {
            let options = WindowOptions {
                show: false,
                focus: false,
                ..Default::default()
            };
            let window = cx
                .open_window(options, |window, cx| {
                    cx.new(|cx| Editor::shared(address, *b"stratalith-demo1", window, cx))
                })
                .unwrap();
            cx.spawn(async move |cx| {
                let start = Instant::now();
                let mut announced = false;
                loop {
                    assert!(
                        start.elapsed() < Duration::from_secs(45),
                        "timed out waiting for the browser"
                    );
                    let done = window
                        .update(cx, |editor, window, cx| {
                            if !announced && editor.draft_status == "Shared document · Connected" {
                                println!("GPUI subscribed");
                                announced = true;
                            }
                            let row = &editor.rows[0].text;
                            if row == "Web" {
                                editor.replace_text_in_range(Some(3..3), " + GPUI", window, cx);
                            }
                            editor.rows[0].text == "Web + GPUI ✓"
                        })
                        .unwrap();
                    if done {
                        break;
                    }
                    cx.background_executor()
                        .timer(Duration::from_millis(20))
                        .await;
                }
                cx.update(|cx| cx.quit()).unwrap();
            })
            .detach();
        });
    }

    fn autosave_edits(view: &mut Editor, window: &mut Window, cx: &mut Context<Editor>) {
        view.paste("# 旅の記録");
        press(view, "enter", window, cx);
        view.replace_text_in_range(None, "temporary", window, cx);

        press(view, "ctrl-z", window, cx);

        assert!(view.rows[1].text.is_empty());
    }

    fn check_reopened_draft(view: &mut Editor, _: &mut Window, _: &mut Context<Editor>) {
        let rows: Vec<_> = view.rows.iter().map(|row| row.text.as_str()).collect();

        assert_eq!(rows, ["旅の記録", ""]);
        assert_eq!(
            view.engine.view().selection_positions().focus().block,
            view.rows[1].id
        );
    }

    fn press(view: &mut Editor, key: &str, window: &mut Window, cx: &mut Context<Editor>) {
        let event = KeyDownEvent {
            keystroke: Keystroke::parse(key).unwrap(),
            is_held: false,
        };
        view.key(&event, window, cx);
    }

    fn backward_selection_paste(view: &mut Editor, window: &mut Window, cx: &mut Context<Editor>) {
        view.replace_text_in_range(None, "L😀R", window, cx);
        press(view, "left", window, cx);
        press(view, "shift-left", window, cx);
        let before = view.engine.view().selection_positions();

        view.paste("**bold**");
        let pasted = view.rows[0].text.clone();
        let caret = view.engine.view().selection_positions();
        press(view, "ctrl-z", window, cx);
        let undone = (
            view.rows[0].text.clone(),
            view.engine.view().selection_positions(),
        );
        press(view, "ctrl-shift-z", window, cx);

        assert_eq!((before.anchor().offset, before.focus().offset), (2, 1));
        assert_eq!(pasted, "LboldR");
        assert_eq!(caret.focus().offset, 5);
        assert_eq!(undone, ("L😀R".into(), before));
        assert_eq!(view.rows[0].text, pasted);
        assert_eq!(view.engine.view().selection_positions(), caret);
    }

    fn code_clipboard(view: &mut Editor, window: &mut Window, cx: &mut Context<Editor>) {
        view.paste("```rs\na😀z\n```");
        let start = view.rows[0].position(1);
        let end = view.rows[0].position("a😀".len());
        view.select(end, false);
        view.select(start, true);

        press(view, "ctrl-x", window, cx);

        assert_eq!(
            cx.read_from_clipboard().and_then(|item| item.text()).as_deref(),
            Some("😀")
        );
        assert_eq!(
            view.engine.document().text_content(start.block).as_deref(),
            Some("az\n")
        );

        press(view, "ctrl-v", window, cx);

        assert_eq!(
            view.engine.document().text_content(start.block).as_deref(),
            Some("a😀z\n")
        );
    }

    fn grapheme_navigation(view: &mut Editor, window: &mut Window, cx: &mut Context<Editor>) {
        view.paste("# a **👍🏽** b");
        let row = &view.rows[0];
        let before = row.position("a ".len());
        let after = row.position("a 👍🏽".len());
        view.select(after, false);

        press(view, "left", window, cx);
        assert_eq!(view.engine.view().selection_positions().focus(), before);

        press(view, "shift-right", window, cx);
        assert_eq!(view.engine.view().selection_positions(), BlockSpan::new(before, after));
        press(view, "right", window, cx);
        assert_eq!(view.engine.view().selection_positions(), BlockSpan::caret(after));
    }

    fn line_navigation(view: &mut Editor, window: &mut Window, cx: &mut Context<Editor>) {
        view.paste("```\nabcdef\nx\nabcdef\n```");
        let first = view.rows[0].position(4);
        view.select(first, false);
        press(view, "down", window, cx);
        assert_eq!(view.engine.view().selection_positions().focus().offset, 8);
        press(view, "shift-down", window, cx);
        let selection = view.engine.view().selection_positions();
        assert_eq!(selection.anchor().offset, 8);
        assert_eq!(selection.focus().offset, 13);
        press(view, "home", window, cx);
        assert_eq!(view.engine.view().selection_positions().focus().offset, 9);
        press(view, "end", window, cx);
        assert_eq!(view.engine.view().selection_positions().focus().offset, 15);
        press(view, "up", window, cx);
        assert_eq!(view.engine.view().selection_positions().focus().offset, 8);
    }

    fn heading_shortcut(view: &mut Editor, window: &mut Window, cx: &mut Context<Editor>) {
        view.replace_text_in_range(None, "#", window, cx);
        // Start a new typing group at the end of the existing marker.
        press(view, "left", window, cx);
        press(view, "right", window, cx);

        view.replace_text_in_range(None, " ", window, cx);
        let heading = view
            .engine
            .document()
            .node(view.rows[0].id)
            .unwrap()
            .kind()
            .clone();
        press(view, "ctrl-z", window, cx);
        let literal = view.rows[0].text.clone();
        press(view, "ctrl-z", window, cx);
        let before_space = view.rows[0].text.clone();
        press(view, "ctrl-shift-z", window, cx);
        let restored_literal = view.rows[0].text.clone();
        press(view, "ctrl-shift-z", window, cx);

        assert!(matches!(
            heading,
            NodeKind::Heading(kind::Heading {
                level: stratalith::HeadingLevel::H1
            })
        ));
        assert_eq!(literal, "# ");
        assert_eq!(before_space, "#");
        assert_eq!(restored_literal, literal);
        assert_eq!(
            view.engine.document().node(view.rows[0].id).unwrap().kind(),
            &heading
        );
    }
}

fn main() {
    #[cfg(feature = "sync")]
    if let [flag, address] = std::env::args().skip(1).collect::<Vec<_>>().as_slice()
        && flag == "--shared"
    {
        return editor::exchange_with_browser(address.to_owned());
    }
    editor::run_contracts();
}
