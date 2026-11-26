// Compile the native editor in this test binary so the scenarios use its real callbacks.
#[allow(dead_code)]
mod editor {
    include!("../src/main.rs");

    pub(super) fn run_contracts() {
        Application::new().run(|cx| {
            for scenario in [backward_selection_paste, heading_shortcut] {
                let options = WindowOptions {
                    show: false,
                    focus: false,
                    ..WindowOptions::default()
                };
                let handle = cx
                    .open_window(options, |window, cx| cx.new(|cx| Editor::new(window, cx)))
                    .unwrap();
                handle.update(cx, scenario).unwrap();
            }
            println!("GPUI paste and heading history scenarios passed");
            cx.quit();
        });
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
                level: stratalith_core::HeadingLevel::H1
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
    editor::run_contracts();
}
