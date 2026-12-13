mod images;
mod input;
mod notes;
#[cfg(feature = "sync")]
mod relay;
mod save;
mod text;

use gpui::prelude::*;
use gpui::*;
use std::ops::{Deref, DerefMut, Range};
use std::time::Instant;
use stratalith::builder::{document, paragraph};
use stratalith::kind;
use stratalith::markdown::{paste_command, serialize_selection};
use stratalith::{
    Affinity, BlockSpan, Command, EditorEngine, ListKind, NodeId, NodeKind, TextBlockPosition,
};
use text::{BlockText, EditorText};

const PLACEHOLDER: &str =
    "Start typing. Type # followed by a space for a heading, or **text** for bold.";
const BODY_SIZE: f32 = 16.;
const LINE_HEIGHT: f32 = 1.65;

enum EditingSession {
    Local(EditorEngine),
    #[cfg(feature = "sync")]
    Shared(relay::Peer),
}

impl Deref for EditingSession {
    type Target = EditorEngine;
    fn deref(&self) -> &EditorEngine {
        match self {
            Self::Local(engine) => engine,
            #[cfg(feature = "sync")]
            Self::Shared(peer) => &peer.session.replica,
        }
    }
}

impl DerefMut for EditingSession {
    fn deref_mut(&mut self) -> &mut EditorEngine {
        match self {
            Self::Local(engine) => engine,
            #[cfg(feature = "sync")]
            Self::Shared(peer) => &mut peer.session.replica,
        }
    }
}

impl EditingSession {
    fn edit(&mut self, command: Command, now: std::time::Duration) -> Result<bool, String> {
        match self {
            Self::Local(engine) => engine
                .execute(command, engine.selection(), Some(now))
                .map(|ops| !ops.is_empty())
                .map_err(|e| e.to_string()),
            #[cfg(feature = "sync")]
            Self::Shared(peer) => peer.edit(command, now),
        }
    }
}

struct Editor {
    engine: EditingSession,
    focus: FocusHandle,
    rows: Vec<BlockText>,
    started: Instant,
    message: Option<String>,
    draft: Option<save::Autosave>,
    draft_status: String,
    saving: bool,
    composition: Option<input::Composition>,
    scroll: ScrollHandle,
    reveal: bool,
    vertical_origin: Option<TextBlockPosition>,
}

impl Editor {
    fn new(
        storage: std::io::Result<save::Draft>,
        window: &mut Window,
        cx: &mut App,
    ) -> Result<Entity<Self>, String> {
        let (engine, draft) = match storage.and_then(|draft| Ok((draft.restore()?, draft))) {
            Ok((Some(engine), draft)) => (engine, Ok(draft)),
            Ok((None, draft)) => (Self::empty_engine()?, Ok(draft)),
            Err(error) => (Self::empty_engine()?, Err(error)),
        };
        Ok(cx.new(|cx| {
            let (draft, status) = match draft.and_then(|draft| draft.start(cx)) {
                Ok(draft) => (Some(draft), String::new()),
                Err(error) => (None, format!("Autosave unavailable: {error}")),
            };
            Self::with_session(EditingSession::Local(engine), draft, status, window, cx)
        }))
    }

    fn empty_engine() -> Result<EditorEngine, String> {
        let doc = document([paragraph([])]).map_err(|error| error.to_string())?;
        let at = TextBlockPosition {
            block: doc.blocks()[0],
            offset: 0,
            affinity: Affinity::Downstream,
        };
        EditorEngine::new(doc, BlockSpan::caret(at)).map_err(|error| error.to_string())
    }

    fn with_session(
        engine: EditingSession,
        draft: Option<save::Autosave>,
        draft_status: String,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) -> Self {
        let focus = cx.focus_handle();
        window.focus(&focus);
        let rows = BlockText::rows(engine.document());
        Self {
            engine,
            draft,
            draft_status,
            focus,
            rows,
            started: Instant::now(),
            message: None,
            saving: false,
            composition: None,
            scroll: ScrollHandle::new(),
            reveal: false,
            vertical_origin: None,
        }
    }

    fn edit(&mut self, command: Command) {
        self.composition = None;
        self.vertical_origin = None;
        match self.engine.edit(command, self.started.elapsed()) {
            Ok(changed) => {
                self.message = None;
                if changed {
                    self.rows = BlockText::rows(self.engine.document());
                    self.reveal = true;
                    if let Some(draft) = &self.draft {
                        match self.engine.snapshot() {
                            Ok(bytes) => draft.enqueue(bytes),
                            Err(error) => self.message = Some(error),
                        }
                    }
                }
            }
            Err(e) => self.message = Some(e.to_string()),
        }
    }

    fn select(&mut self, pos: TextBlockPosition, extend: bool) {
        self.vertical_origin = None;
        let anchor = if extend {
            self.engine.view().selection_positions().anchor()
        } else {
            pos
        };
        if let Err(e) = self
            .engine
            .view()
            .track_selection(BlockSpan::new(anchor, pos))
            .and_then(|s| self.engine.set_selection(s))
        {
            self.message = Some(e.to_string());
        }
    }

    fn row_index(&self, pos: TextBlockPosition) -> usize {
        self.rows.iter().position(|r| r.id == pos.block).unwrap()
    }

    fn hit(&self, point: Point<Pixels>) -> Option<TextBlockPosition> {
        let mut nearest = None;
        for row in &self.rows {
            let Some(layout) = &row.layout else { continue };
            let byte = layout.index_for_position(point).unwrap_or_else(|i| i);
            let bounds = layout.bounds();
            let distance = (bounds.top() - point.y)
                .max(point.y - bounds.bottom())
                .max(px(0.));
            if nearest.is_none_or(|(d, _)| distance < d) {
                nearest = Some((distance, row.position(byte)));
            }
        }
        nearest.map(|(_, p)| p)
    }

    fn navigate(&mut self, key: &str, shift: bool, edge: bool, word: bool) {
        let selection = self.engine.view().selection_positions();
        let pos = selection.focus();
        let index = self.row_index(pos);
        let row = &self.rows[index];
        let byte = row.boundaries[pos.offset];
        let vertical = matches!(key, "up" | "down") && !edge;
        let origin = self.vertical_origin.unwrap_or(pos);
        let next = match key {
            "left" | "right" if !shift && selection.anchor() != pos => {
                let [start, end] = selection.ordered_endpoints(self.engine.document()).unwrap();
                if key == "left" { start } else { end }
            }
            "home" if edge || word => self.rows[0].position(0),
            "end" if edge || word => self.rows.last().unwrap().position(usize::MAX),
            "home" => row.line_edge(byte, false),
            "end" => row.line_edge(byte, true),
            "left" if edge => row.line_edge(byte, false),
            "right" if edge => row.line_edge(byte, true),
            "left" if word && byte > 0 => row.word_edge(byte, true),
            "right" if word && byte < row.text.len() => row.word_edge(byte, false),
            "left" if pos.offset > 0 => row.grapheme_edge(byte, true),
            "right" if pos.offset + 1 < row.boundaries.len() => {
                row.grapheme_edge(byte, false)
            }
            "left" if index > 0 => self.rows[index - 1].position(usize::MAX),
            "right" if index + 1 < self.rows.len() => self.rows[index + 1].position(0),
            "up" if edge => self.rows[0].position(0),
            "down" if edge => self.rows.last().unwrap().position(usize::MAX),
            "up" | "down" => self.vertical_position(index, pos, origin, key == "up"),
            _ => pos,
        };
        self.select(next, shift);
        if vertical {
            self.vertical_origin = Some(origin);
        }
        self.reveal = true;
    }

    fn vertical_position(
        &self,
        index: usize,
        pos: TextBlockPosition,
        origin: TextBlockPosition,
        up: bool,
    ) -> TextBlockPosition {
        let row = &self.rows[index];
        let source = &self.rows[self.row_index(origin)];
        let byte = row.boundaries[pos.offset];
        let source_byte = source.boundaries[origin.offset];
        let neighbor = if up { index.checked_sub(1) } else { Some(index + 1) }
            .and_then(|i| self.rows.get(i));
        if let Some(layout) = &row.layout
            && let Some(mut point) = layout.position_for_index(byte)
            && let Some(goal) = source.layout.as_ref().and_then(|l| l.position_for_index(source_byte))
        {
            point.x = goal.x;
            point.y += layout.line_height() * if up { -0.5 } else { 1.5 };
            let target = if point.y < layout.bounds().top() || point.y >= layout.bounds().bottom() {
                neighbor.and_then(|row| row.layout.as_ref().map(|layout| (row, layout)))
            } else {
                Some((row, layout))
            };
            if let Some((target, target_layout)) = target {
                if target.id != row.id {
                    let bounds = target_layout.bounds();
                    point.y = if up { bounds.bottom() - px(1.) } else { bounds.top() + px(1.) };
                }
                return target.position(target_layout.index_for_position(point).unwrap_or_else(|i| i));
            }
        }

        // After an edit the rows exist before their layouts are measured again.
        let column = origin.offset - source.position(source.logical_line(source_byte).start).offset;
        let current = row.logical_line(byte);
        let destination = if up && current.start > 0 {
            Some((row, row.logical_line(current.start - 1)))
        } else if !up && current.end < row.text.len() {
            Some((row, row.logical_line(current.end + 1)))
        } else {
            neighbor.map(|row| (row, row.logical_line(if up { row.text.len() } else { 0 })))
        };
        destination.map_or(pos, |(row, line)| {
            let offset = (row.position(line.start).offset + column).min(row.position(line.end).offset);
            row.position(row.boundaries[offset])
        })
    }

    fn paste(&mut self, text: &str) {
        match paste_command(&self.engine, self.engine.selection(), text) {
            Ok(Some(command)) => self.edit(command),
            Ok(None) => (),
            Err(error) => self.message = Some(error.to_string()),
        }
    }

    fn key(&mut self, event: &KeyDownEvent, window: &mut Window, cx: &mut Context<Self>) {
        if self.composition.is_some() {
            return;
        }
        let key = event.keystroke.key.as_str();
        let mods = event.keystroke.modifiers;
        let shortcut = mods.platform || mods.control;
        let word = if cfg!(target_os = "macos") {
            mods.alt
        } else {
            mods.control
        };
        let sel = self.engine.view().selection_positions();
        match (key, shortcut) {
            ("s", true) if !mods.shift && !mods.alt => {
                if !event.is_held {
                    self.save_markdown(cx);
                }
            }
            ("z", true) if !mods.shift => self.edit(Command::Undo),
            ("z" | "y", true) => self.edit(Command::Redo),
            ("a", true) => {
                self.select(self.rows[0].position(0), false);
                self.select(self.rows.last().unwrap().position(usize::MAX), true);
            }
            ("c" | "x", true) if sel.anchor() != sel.focus() => {
                match serialize_selection(self.engine.document(), sel) {
                    Ok(text) => {
                        cx.write_to_clipboard(ClipboardItem::new_string(text));
                        if key == "x" {
                            self.edit(Command::ReplaceRange {
                                target: self.engine.selection(),
                                text: String::new(),
                            });
                        }
                    }
                    Err(e) => self.message = Some(e.to_string()),
                }
            }
            ("v", true) => {
                if let Some(text) = cx.read_from_clipboard().and_then(|i| i.text()) {
                    self.paste(&text);
                }
            }
            ("left" | "right" | "up" | "down" | "home" | "end", _) => {
                self.navigate(key, mods.shift, mods.platform, word)
            }
            ("backspace" | "delete", _)
                if (word || mods.platform) && self.selected_bytes().is_empty() =>
            {
                let row = &self.rows[self.row_index(sel.focus())];
                let backward = key == "backspace";
                let byte = row.boundaries[sel.focus().offset];
                let focus = if mods.platform {
                    row.position(if backward { 0 } else { row.text.len() })
                } else {
                    row.word_edge(byte, backward)
                };
                if focus.offset == sel.focus().offset {
                    self.edit(if backward {
                        Command::Backspace
                    } else {
                        Command::Delete
                    });
                } else {
                    self.edit(Command::ReplaceRange {
                        target: self
                            .engine
                            .view()
                            .track_selection(BlockSpan::new(sel.focus(), focus))
                            .unwrap(),
                        text: String::new(),
                    });
                }
            }
            ("backspace", false) => self.edit(Command::Backspace),
            ("delete", false) => self.edit(Command::Delete),
            ("enter", false) if mods.shift => self.edit(Command::InsertHardBreak),
            ("enter", false) => self.edit(Command::Enter),
            ("tab", false) if mods.shift => self.edit(Command::OutdentListItem),
            ("tab", false) => self.edit(Command::IndentListItem),
            _ => return,
        }
        window.prevent_default();
        cx.stop_propagation();
        cx.notify();
    }
}

struct RenderSelection {
    bytes: Range<usize>,
    caret: Option<TextBlockPosition>,
}

impl Editor {
    fn text_element(
        &mut self,
        index: usize,
        selection: &RenderSelection,
        placeholder: bool,
        foreground: Hsla,
        window: &Window,
    ) -> Div {
        let start = self.rows[index].start;
        let row = &mut self.rows[index];
        let len = row.text.len();
        let local = |byte: usize| byte.saturating_sub(start).min(len);
        let selected = local(selection.bytes.start)..local(selection.bytes.end);
        let mut highlights = Vec::new();
        for (range, style) in &row.styles {
            for (slice, active) in [
                (range.start..range.end.min(selected.start), false),
                (
                    range.start.max(selected.start)..range.end.min(selected.end),
                    true,
                ),
                (range.start.max(selected.end)..range.end, false),
            ] {
                if !slice.is_empty() {
                    let mut style = *style;
                    if active {
                        style.background_color = Some(rgba(0x4285f477).into());
                    }
                    highlights.push((slice, style));
                }
            }
        }
        let mut text = row.text.clone();
        let mut caret = selection
            .caret
            .filter(|focus| row.id == focus.block)
            .map(|focus| row.boundaries[focus.offset]);
        if let Some(mark) = &self.composition {
            let replaced = local(mark.target.start)..local(mark.target.end);
            let first = (start..=start + len).contains(&mark.target.start);
            if first || !replaced.is_empty() {
                let insert = if first { mark.text.as_str() } else { "" };
                text.replace_range(replaced.clone(), insert);
                highlights.clear();
                if first {
                    highlights.push((
                        replaced.start..replaced.start + insert.len(),
                        HighlightStyle {
                            underline: Some(UnderlineStyle {
                                thickness: px(1.),
                                ..Default::default()
                            }),
                            ..Default::default()
                        },
                    ));
                }
                caret = first.then_some(replaced.start + mark.selected.end);
            }
        } else if placeholder {
            text = PLACEHOLDER.into();
            highlights = vec![(
                0..text.len(),
                HighlightStyle {
                    color: Some(rgb(0x808080).into()),
                    ..Default::default()
                },
            )];
        }
        if text.is_empty() || text.ends_with('\n') {
            text.push('\u{200b}');
        }
        let styled = StyledText::new(text).with_highlights(highlights);
        let layout = styled.layout().clone();
        row.layout = Some(layout.clone());
        let mut element = div().relative().w_full().child(EditorText(styled));
        if let Some(caret) = caret
            && self.focus.is_focused(window)
        {
            let scroll = self.scroll.clone();
            let reveal = self.reveal;
            element = element.child(
                canvas(
                    |_, _, _| (),
                    move |_, _, window, _| {
                        if let Some(origin) = layout.position_for_index(caret) {
                            let h = layout.line_height();
                            window.paint_quad(fill(
                                Bounds::new(origin, size(px(1.5), h)),
                                foreground,
                            ));
                            if reveal {
                                let viewport = scroll.bounds();
                                let delta = if origin.y < viewport.top() {
                                    viewport.top() - origin.y
                                } else {
                                    (viewport.bottom() - origin.y - h).min(px(0.))
                                };
                                if delta != px(0.) {
                                    let mut offset = scroll.offset();
                                    offset.y += delta;
                                    scroll.set_offset(offset);
                                    window.refresh();
                                }
                            }
                        }
                    },
                )
                .absolute()
                .inset_0(),
            );
        }
        element
    }

    fn block(
        &mut self,
        id: NodeId,
        list_depth: usize,
        next: &mut usize,
        selection: &RenderSelection,
        foreground: Hsla,
        window: &Window,
    ) -> Div {
        let doc = self.engine.document();
        let node = doc.node(id).unwrap();
        let kind = node.kind();
        assert!(kind.is_block(), "expected a block");
        let panel = rgba(0x88888822);
        match kind {
            NodeKind::Paragraph(_) | NodeKind::Heading(_) | NodeKind::CodeBlock(_) => {
                let placeholder = matches!(kind, NodeKind::Paragraph(_))
                    && doc.blocks() == [id]
                    && self.rows[*next].text.is_empty();
                let mut frame = div().w_full();
                match kind {
                    NodeKind::Heading(kind::Heading { level }) => {
                        let font_size = [32., 24., 18.72, 16., 13.28, 10.72][*level as usize];
                        frame = frame
                            .text_size(px(font_size))
                            .line_height(px(font_size * LINE_HEIGHT))
                            .when(*level as usize == 0, |s| s.mb(px(32. * 0.67 - 16.)))
                            .font_weight(FontWeight::BOLD);
                    }
                    NodeKind::CodeBlock(_) => {
                        frame = frame.p_3().rounded_sm().bg(panel).font_family("monospace")
                    }
                    _ => (),
                }
                let text = self.text_element(*next, selection, placeholder, foreground, window);
                frame = frame.child(text);
                for url in &self.rows[*next].images {
                    frame = frame.child(img(url.clone()).max_w_full());
                }
                *next += 1;
                frame
            }
            NodeKind::ThematicBreak(_) => div().w_full().h_px().bg(rgb(0x808080)),
            NodeKind::BlockHtml(kind::BlockHtml(value)) => div()
                .p_3()
                .bg(panel)
                .font_family("monospace")
                .child(value.clone()),
            _ => {
                let mut frame = div().flex().flex_col().w_full().gap_4();
                let mut list = None;
                match kind {
                    NodeKind::BlockQuote(_) => {
                        frame = frame.border_l_3().border_color(rgb(0x808080)).pl_4()
                    }
                    NodeKind::List(kind::List { kind, tight }) => {
                        list = Some(*kind);
                        frame = frame.when(*tight, |s| s.gap_0());
                    }
                    NodeKind::ListItem(_) => {
                        let parent = node.parent().and_then(|id| doc.node(id));
                        if matches!(
                            parent.map(|n| n.kind()),
                            Some(NodeKind::List(kind::List { tight: true, .. }))
                        ) {
                            frame = frame.gap_0();
                        }
                    }
                    _ => (),
                }
                let children = node.children().to_vec();
                for (i, child) in children.into_iter().enumerate() {
                    let body = self.block(
                        child,
                        list_depth + usize::from(list.is_some()),
                        next,
                        selection,
                        foreground,
                        window,
                    );
                    frame = frame.child(if let Some(kind) = list {
                        let marker = div()
                            .flex()
                            .justify_end()
                            .items_center()
                            .min_w(px(40.))
                            .h(px(BODY_SIZE * LINE_HEIGHT));
                        let marker = match kind {
                            ListKind::Bullet => {
                                let shape = div().size(px(5.));
                                let shape = match list_depth {
                                    0 => shape.rounded_full().bg(foreground),
                                    1 => shape.rounded_full().border_1().border_color(foreground),
                                    _ => shape.bg(foreground),
                                };
                                marker.pr(px(12.)).child(shape)
                            }
                            ListKind::Ordered { start } => {
                                marker.pr(px(5.)).child(format!("{}.", start as usize + i))
                            }
                        };
                        div()
                            .flex()
                            .child(marker)
                            .child(div().flex_1().min_w_0().child(body))
                    } else {
                        body
                    });
                }
                frame
            }
        }
    }
}

impl Render for Editor {
    fn render(&mut self, window: &mut Window, cx: &mut Context<Self>) -> impl IntoElement {
        let dark = matches!(
            window.appearance(),
            WindowAppearance::Dark | WindowAppearance::VibrantDark
        );
        let foreground: Hsla = if dark { white() } else { black() };
        let padding = (window.viewport_size().height * 0.06).clamp(px(24.), px(64.));
        let mut column = div()
            .w_full()
            .max_w(px(672.))
            .mx_auto()
            .flex()
            .flex_col()
            .gap_4()
            .py(padding)
            .children(self.message.clone());
        let mut next = 0;
        let bytes = self.selected_bytes();
        let selection = RenderSelection {
            caret: bytes
                .is_empty()
                .then(|| self.engine.view().selection_positions().focus()),
            bytes,
        };
        for id in self.engine.document().blocks().to_vec() {
            column = column.child(self.block(id, 0, &mut next, &selection, foreground, window));
        }
        self.reveal = false;
        let entity = cx.entity();
        let focus = self.focus.clone();
        let editor = div()
            .id("editor")
            .flex_1()
            .min_h_0()
            .relative()
            .overflow_y_scroll()
            .track_scroll(&self.scroll)
            .px_5()
            .text_size(px(BODY_SIZE))
            .line_height(px(BODY_SIZE * LINE_HEIGHT))
            .cursor_text()
            .track_focus(&self.focus)
            .on_key_down(cx.listener(Self::key))
            .on_mouse_down(
                MouseButton::Left,
                cx.listener(|view, event: &MouseDownEvent, window, cx| {
                    window.focus(&view.focus);
                    let pos = view.hit(event.position);
                    view.finish_composition();
                    if let Some(pos) = pos
                        && pos.to_node_position(view.engine.document()).is_ok()
                    {
                        let row = &view.rows[view.row_index(pos)];
                        if (event.modifiers.platform || event.modifiers.control)
                            && let Some((_, url)) = row
                                .links
                                .iter()
                                .find(|(range, _)| range.contains(&row.boundaries[pos.offset]))
                        {
                            cx.open_url(url);
                        } else if event.click_count >= 3 {
                            let end = row.position(usize::MAX);
                            view.select(row.position(0), false);
                            view.select(end, true);
                        } else if event.click_count == 2 {
                            let byte = row.boundaries[pos.offset];
                            let left = row.text[..byte]
                                .trim_end_matches(char::is_alphanumeric)
                                .len();
                            let right = row.text.len()
                                - row.text[byte..]
                                    .trim_start_matches(char::is_alphanumeric)
                                    .len();
                            let end = row.position(right);
                            view.select(row.position(left), false);
                            view.select(end, true);
                        } else {
                            view.select(pos, event.modifiers.shift);
                        }
                    }
                    cx.notify();
                }),
            )
            .on_mouse_move(cx.listener(|view, event: &MouseMoveEvent, _, cx| {
                if event.dragging()
                    && let Some(pos) = view.hit(event.position)
                {
                    view.select(pos, true);
                    cx.notify();
                }
            }))
            .child(column)
            .child(
                canvas(
                    |_, _, _| (),
                    move |bounds, _, window, cx| {
                        window.handle_input(&focus, ElementInputHandler::new(bounds, entity), cx);
                    },
                )
                .absolute()
                .inset_0(),
            );
        let save = div()
            .id("save-markdown")
            .cursor_pointer()
            .px_3()
            .py_1()
            .on_click(cx.listener(|view, _, _, cx| view.save_markdown(cx)))
            .child("Export Markdown…");
        div()
            .size_full()
            .flex()
            .flex_col()
            .bg(if dark { black() } else { white() })
            .text_color(foreground)
            .child(editor)
            .child(
                div()
                    .flex()
                    .items_center()
                    .justify_end()
                    .child(self.draft_status.clone())
                    .child(save),
            )
    }
}

fn main() {
    #[cfg(feature = "sync")]
    let relay = match std::env::args().skip(1).collect::<Vec<_>>().as_slice() {
        [] => None,
        [flag, address] if flag == "--relay" => Some(address.clone()),
        _ => {
            eprintln!("Usage: stratalith-gpui-example [--relay HOST:PORT]");
            std::process::exit(2);
        }
    };
    let app = Application::new();
    let client = images::ImageClient(app.background_executor());
    app.with_http_client(std::sync::Arc::new(client))
        .run(move |cx| {
            cx.on_window_closed(|cx| cx.quit()).detach();
            cx.open_window(WindowOptions::default(), move |window, cx| {
                #[cfg(not(feature = "sync"))]
                let relay = None;
                window.set_window_title("Stratalith Notes");
                cx.new(|cx| notes::Notebook::new(relay, window, cx))
            })
            .expect("open the Markdown editor window");
            cx.activate(true);
        });
}
