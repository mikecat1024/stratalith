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
                ("nested-clipboard", nested_item_clipboard),
                ("code-clipboard", code_clipboard),
                ("grapheme-navigation", grapheme_navigation),
                ("collapse-all", collapse_all),
                ("delete-word", delete_word),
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
            block_navigation_scrolls(cx);
            floating_controls(cx);
            shared_table_layout(cx);
            nested_list_first_frame(cx);
            down_arrow_enters_nested_ordered_item_before_redraw(cx);
            std::fs::remove_dir_all(directory).unwrap();
            println!("GPUI editing and draft recovery scenarios passed");
            cx.quit();
        });
    }

    fn block_navigation_scrolls(cx: &mut App) {
        let options = WindowOptions {
            show: false,
            focus: false,
            ..WindowOptions::default()
        };
        let handle = cx
            .open_window(options, |window, cx| {
                cx.new(|cx| {
                    let mut editor = Editor::with_session(
                        EditingSession::Local(Editor::empty_engine()),
                        None,
                        String::new(),
                        window,
                        cx,
                    );
                    editor.paste(&vec!["line"; 100].join("\n\n"));
                    editor.reveal = false;
                    editor
                })
            })
            .unwrap();

        handle
            .update(cx, |view, window, cx| {
                press(view, "ctrl-a", window, cx);
                press(view, "up", window, cx);
            })
            .unwrap();
        for _ in 0..2 {
            cx.update_window(handle.into(), |_, window, cx| window.draw(cx).clear())
                .unwrap();
        }

        handle
            .update(cx, |view, window, _| {
                assert_eq!(view.selected_roots(), Some(98..99));
                let bounds = view.rows[98].layout.as_ref().unwrap().bounds();
                assert!(bounds.bottom() <= view.scroll.bounds().bottom() + px(1.));
                assert!(bounds.top() >= view.scroll.bounds().top());
                window.remove_window();
            })
            .unwrap();
    }

    fn floating_controls(cx: &mut App) {
        let source = "Before\n\n| A | B |\n| --- | --- |\n| C | D |\n\nAfter";
        let options = WindowOptions {
            show: false,
            focus: false,
            ..WindowOptions::default()
        };
        let handle = cx
            .open_window(options, |window, cx| {
                cx.new(|cx| {
                    let mut editor = Editor::with_session(
                        EditingSession::Local(Editor::empty_engine()),
                        None,
                        String::new(),
                        window,
                        cx,
                    );
                    editor.paste(source);
                    editor
                })
            })
            .unwrap();
        let draw = |cx: &mut App| {
            cx.update_window(handle.into(), |_, window, cx| window.draw(cx).clear())
                .unwrap();
        };
        let click = |cx: &mut App, name: &str| {
            handle
                .update(cx, |view, _, cx| {
                    let p = view
                        .controls
                        .button_center(name)
                        .unwrap_or_else(|| panic!("Missing {name}"));
                    assert!(view.controls.down(p));
                    view.release_control(p);
                    cx.notify();
                })
                .unwrap();
            draw(cx);
        };
        let drag = |cx: &mut App, name: &str, destination: usize, after: bool| {
            let end = handle
                .update(cx, |view, _, cx| {
                    let start = view.controls.button_center(name).unwrap();
                    let bounds = view.rows[destination].layout.as_ref().unwrap().bounds();
                    let end = if after {
                        bounds.bottom_right()
                    } else {
                        bounds.origin
                    };
                    assert!(view.controls.down(start));
                    view.controls.move_pointer(end, true);
                    cx.notify();
                    end
                })
                .unwrap();
            draw(cx);
            handle
                .update(cx, |view, _, cx| {
                    view.release_control(end);
                    cx.notify();
                })
                .unwrap();
        };
        for (label, cell, expected) in [
            (
                "+ Row",
                1,
                "Before\n\n| A | B |\n| --- | --- |\n| C | D |\n|  |  |\n\nAfter",
            ),
            (
                "+ Below",
                1,
                "Before\n\n| A | B |\n| --- | --- |\n|  |  |\n| C | D |\n\nAfter",
            ),
            (
                "+ Column",
                1,
                "Before\n\n| A | B |  |\n| --- | --- | --- |\n| C | D |  |\n\nAfter",
            ),
            (
                "+ Right",
                1,
                "Before\n\n| A |  | B |\n| --- | --- | --- |\n| C |  | D |\n\nAfter",
            ),
            (
                "Row ↓",
                1,
                "Before\n\n| C | D |\n| --- | --- |\n| A | B |\n\nAfter",
            ),
            (
                "Column →",
                1,
                "Before\n\n| B | A |\n| --- | --- |\n| D | C |\n\nAfter",
            ),
            (
                "Delete row",
                1,
                "Before\n\n| C | D |\n| --- | --- |\n\nAfter",
            ),
            (
                "Delete column",
                1,
                "Before\n\n| B |\n| --- |\n| D |\n\nAfter",
            ),
            (
                "Block ↑",
                1,
                "| A | B |\n| --- | --- |\n| C | D |\n\nBefore\n\nAfter",
            ),
            (
                "Block ↓",
                1,
                "Before\n\nAfter\n\n| A | B |\n| --- | --- |\n| C | D |",
            ),
            (
                "+ Above",
                4,
                "Before\n\n| A | B |\n| --- | --- |\n|  |  |\n| C | D |\n\nAfter",
            ),
            (
                "+ Left",
                4,
                "Before\n\n| A |  | B |\n| --- | --- | --- |\n| C |  | D |\n\nAfter",
            ),
            (
                "Row ↑",
                4,
                "Before\n\n| C | D |\n| --- | --- |\n| A | B |\n\nAfter",
            ),
            (
                "Column ←",
                4,
                "Before\n\n| B | A |\n| --- | --- |\n| D | C |\n\nAfter",
            ),
        ] {
            draw(cx);
            handle
                .update(cx, |view, _, cx| {
                    let p = view.rows[cell].layout.as_ref().unwrap().bounds().center();
                    view.controls.move_pointer(p, false);
                    cx.notify();
                })
                .unwrap();
            draw(cx);

            match label {
                "Row ↑" => drag(cx, "Row", 1, false),
                "Row ↓" => drag(cx, "Row", 4, true),
                "Column ←" => drag(cx, "Column", 1, false),
                "Column →" => drag(cx, "Column", 4, true),
                "Block ↑" => drag(cx, "Block", 0, false),
                "Block ↓" => drag(cx, "Block", 5, true),
                "+ Above" | "+ Below" | "Delete row" => {
                    click(cx, "Row");
                    click(
                        cx,
                        match label {
                            "+ Above" => "Insert row above",
                            "+ Below" => "Insert row below",
                            _ => label,
                        },
                    );
                }
                "+ Left" | "+ Right" | "Delete column" => {
                    click(cx, "Column");
                    click(
                        cx,
                        match label {
                            "+ Left" => "Insert column left",
                            "+ Right" => "Insert column right",
                            _ => label,
                        },
                    );
                }
                _ => click(cx, label),
            }

            handle
                .update(cx, |view, window, cx| {
                    let edited = view.markdown.serialize(view.engine.document()).unwrap();
                    assert_eq!(edited.trim_end(), expected, "{label}");

                    press(view, "ctrl-z", window, cx);

                    let restored = view.markdown.serialize(view.engine.document()).unwrap();
                    assert_eq!(restored.trim_end(), source, "undo {label}");
                })
                .unwrap();
        }
        draw(cx);
        handle
            .update(cx, |view, _, cx| {
                let last = view.rows[5].layout.as_ref().unwrap().bounds();
                let p = view.rows[1].layout.as_ref().unwrap().bounds().center();
                let start = point(last.left() - px(6.), last.center().y);
                let end = point(start.x, p.y);
                assert!(view.controls.down(start));
                view.move_control(end, true);
                view.release_control(end);
                view.move_control(p, false);
                cx.notify();
            })
            .unwrap();
        draw(cx);

        drag(cx, "Block", 0, false);

        handle
            .update(cx, |view, window, _| {
                assert_eq!(view.selected_roots(), Some(0..2));
                window.remove_window();
            })
            .unwrap();
    }

    fn nested_list_first_frame(cx: &mut App) {
        let text = "日本語の折り返し".repeat(10);
        let source = (0..18)
            .map(|depth| format!("{}1. {text}", "   ".repeat(depth)))
            .collect::<Vec<_>>()
            .join("\n");
        let options = WindowOptions {
            show: false,
            focus: false,
            ..WindowOptions::default()
        };

        let start = Instant::now();
        let handle = cx
            .open_window(options, |window, cx| {
                cx.new(|cx| {
                    let mut editor = Editor::with_session(
                        EditingSession::Local(Editor::empty_engine()),
                        None,
                        String::new(),
                        window,
                        cx,
                    );
                    editor.paste(&source);
                    editor
                })
            })
            .unwrap();
        let elapsed = start.elapsed();

        assert!(elapsed < std::time::Duration::from_secs(2), "{elapsed:?}");
        handle
            .update(cx, |view, window, _| {
                assert_eq!(view.rows.len(), 18);
                let right = (window.viewport_size().width + px(STYLES.page.width)) / 2.;
                for row in &view.rows {
                    let layout = row.layout.as_ref().unwrap();

                    let bounds = layout.bounds();
                    let end = layout.position_for_index(row.text.len()).unwrap();

                    assert!(bounds.size.width > px(0.), "{bounds:?}");
                    assert!(bounds.right() <= right + px(1.), "{bounds:?}");
                    assert!(end.x <= right + px(1.), "{end:?}");
                    assert!(end.y > bounds.top(), "{bounds:?}");
                }
                window.remove_window();
            })
            .unwrap();
    }

    fn shared_table_layout(cx: &mut App) {
        let long = "日本語の折り返し".repeat(20);
        let source = format!(
            "| A | B |\n| --- | --- |\n| {long} | D |\n\n:::note\n[[Help]]\n:::\n\n```mermaid\nA --> B\n```\n\n{long}"
        );
        let options = WindowOptions {
            show: false,
            focus: false,
            ..WindowOptions::default()
        };
        let handle = cx
            .open_window(options, |window, cx| {
                cx.new(|cx| {
                    let mut editor = Editor::with_session(
                        EditingSession::Local(Editor::empty_engine()),
                        None,
                        String::new(),
                        window,
                        cx,
                    );
                    editor.paste(&source);
                    editor
                })
            })
            .unwrap();
        cx.update_window(handle.into(), |_, window, cx| {
            window.draw(cx).clear();
        })
        .unwrap();
        handle
            .update(cx, |view, window, cx| {
                let cell = &view.rows[1];
                let layout = cell.layout.as_ref().unwrap();
                let point = layout.position_for_index(0).unwrap();
                let header = cell.id;
                let below = view.rows[3].id;

                let position = view.hit(point).unwrap();
                view.select(position, false);
                press(view, "down", window, cx);
                let focus = view.engine.view().selection_positions().focus();

                assert_eq!(position.block, header);
                assert_eq!(focus.block, below);
                assert_eq!(view.rows[4].text, "Help");
                for row in [&view.rows[2], view.rows.last().unwrap()] {
                    let layout = row.layout.as_ref().unwrap();

                    let bounds = layout.bounds();
                    let end = layout.position_for_index(row.text.len()).unwrap();
                    let right = (window.viewport_size().width + px(STYLES.page.width)) / 2.;

                    assert!(bounds.right() <= right + px(1.), "{bounds:?}");
                    assert!(bounds.size.width <= px(STYLES.page.width));
                    assert!(end.y > bounds.top());
                }
                window.remove_window();
            })
            .unwrap();
    }

    fn down_arrow_enters_nested_ordered_item_before_redraw(cx: &mut App) {
        use stratalith::builder::{block, text};

        let list = kind::List {
            kind: stratalith::ListKind::Ordered { start: 1 },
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

    fn nested_item_clipboard(view: &mut Editor, window: &mut Window, cx: &mut Context<Editor>) {
        let source = "1. parent\n   1. child\n      1. hogehoge";
        view.paste(source);
        view.select(view.rows[2].position(0), false);
        view.select(view.rows[2].position(8), true);

        press(view, "ctrl-c", window, cx);
        press(view, "ctrl-v", window, cx);
        let markdown = view.markdown.serialize(view.engine.document()).unwrap();

        assert_eq!(markdown.trim_end(), source);
    }

    fn code_clipboard(view: &mut Editor, window: &mut Window, cx: &mut Context<Editor>) {
        view.paste("```rs\na😀z\n```");
        let start = view.rows[0].position(1);
        let end = view.rows[0].position("a😀".len());
        view.select(end, false);
        view.select(start, true);

        press(view, "ctrl-x", window, cx);

        assert_eq!(
            cx.read_from_clipboard()
                .and_then(|item| item.text())
                .as_deref(),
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

    fn collapse_all(view: &mut Editor, window: &mut Window, cx: &mut Context<Editor>) {
        view.paste("one\n\ntwo");
        press(view, "ctrl-a", window, cx);

        press(view, "right", window, cx);

        let end = view.rows[1].position(3);
        assert_eq!(
            view.engine.view().selection_positions(),
            BlockSpan::caret(end)
        );
    }

    fn delete_word(view: &mut Editor, window: &mut Window, cx: &mut Context<Editor>) {
        view.paste("abc[[Help]]");
        view.select(view.rows[0].position(usize::MAX), false);
        let key = if cfg!(target_os = "macos") {
            "alt-backspace"
        } else {
            "ctrl-backspace"
        };

        press(view, key, window, cx);

        assert_eq!(view.rows[0].text, "abc");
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
        assert_eq!(
            view.engine.view().selection_positions(),
            BlockSpan::new(before, after)
        );
        press(view, "right", window, cx);
        assert_eq!(
            view.engine.view().selection_positions(),
            BlockSpan::caret(after)
        );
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
