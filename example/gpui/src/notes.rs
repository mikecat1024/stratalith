use super::{Editor, NodeKind, kind, save};
use gpui::prelude::*;
use gpui::*;
use std::fs;
use std::hash::{BuildHasher, RandomState};
use std::io;
use std::path::{Path, PathBuf};

const ORIGINAL: [u8; 16] = *b"stratalith-demo1";

struct Note {
    id: [u8; 16],
    title: String,
    editor: Option<(Entity<Editor>, Subscription)>,
}

impl Note {
    fn new(id: [u8; 16], title: String) -> Self {
        Self {
            id,
            title,
            editor: None,
        }
    }
}

pub(super) struct Notebook {
    notes: Vec<Note>,
    active: usize,
    directory: io::Result<PathBuf>,
    catalog: Option<PathBuf>,
    relay: Option<String>,
    error: Option<String>,
    open_error: Option<String>,
}

impl Notebook {
    pub(super) fn new(relay: Option<String>, window: &mut Window, cx: &mut Context<Self>) -> Self {
        let directory = save::Draft::app_directory();
        let catalog = directory
            .as_ref()
            .ok()
            .map(|directory| match relay.as_ref() {
                Some(address) => {
                    let address = hex(address.as_bytes());
                    directory.join("relays").join(address).join("notes.tsv")
                }
                None => directory.join("notes.tsv"),
            });
        let (mut notes, error) = match catalog.as_deref().map(read_catalog).transpose() {
            Ok(notes) => (notes.unwrap_or_default(), None),
            Err(error) => (Vec::new(), Some(format!("Could not load notes: {error}"))),
        };
        if !notes.iter().any(|note| note.id == ORIGINAL) {
            notes.insert(0, Note::new(ORIGINAL, String::new()));
        }
        let mut notebook = Self {
            active: 0,
            notes,
            directory,
            catalog,
            relay,
            error,
            open_error: None,
        };
        let original = notebook
            .notes
            .iter()
            .position(|note| note.id == ORIGINAL)
            .unwrap();
        notebook.open(original, window, cx);
        notebook
    }

    fn load(&self, id: [u8; 16], window: &mut Window, cx: &mut App) -> Result<Entity<Editor>, String> {
        #[cfg(feature = "sync")]
        if let Some(address) = &self.relay {
            return Editor::shared(address.clone(), id, window, cx);
        }
        let draft = self
            .directory
            .as_ref()
            .map_err(|error| io::Error::new(error.kind(), error.to_string()))
            .and_then(|root| {
                if id == ORIGINAL {
                    save::Draft::open(root)
                } else {
                    save::Draft::open(&root.join("notes").join(hex(&id)))
                }
            });
        Editor::new(draft, window, cx)
    }

    fn open(&mut self, index: usize, window: &mut Window, cx: &mut Context<Self>) {
        let note = &self.notes[index];
        let editor = match &note.editor {
            Some((editor, _)) => Ok(editor.clone()),
            None => self.load(note.id, window, cx),
        };
        self.activate(index, editor, window, cx);
    }

    fn activate(
        &mut self,
        index: usize,
        editor: Result<Entity<Editor>, String>,
        window: &mut Window,
        cx: &mut Context<Self>,
    ) {
        let editor = match editor {
            Ok(editor) => editor,
            Err(error) => {
                self.open_error = Some(format!("Could not open note: {error}"));
                cx.notify();
                return;
            }
        };
        self.open_error = None;
        if let Some((editor, _)) = &self.notes[self.active].editor {
            editor.update(cx, |editor, _| editor.finish_composition());
        }
        if self.notes[index].editor.is_none() {
            if self.relay.is_none() {
                self.update_title(index, editor.read(cx));
            }
            let observer = cx.observe(&editor, move |notebook, editor, cx| {
                let editor = editor.read(cx);
                if notebook.relay.is_none() || editor.draft_status == "Shared document · Connected"
                {
                    if notebook.update_title(index, editor) {
                        cx.notify();
                    }
                }
            });
            self.notes[index].editor = Some((editor.clone(), observer));
        }
        self.active = index;
        window.focus(&editor.read(cx).focus);
        cx.notify();
    }

    fn create(&mut self, window: &mut Window, cx: &mut Context<Self>) {
        let random = RandomState::new();
        let mut id = [0; 16];
        id[..8].copy_from_slice(&random.hash_one(0u8).to_le_bytes());
        id[8..].copy_from_slice(&random.hash_one(1u8).to_le_bytes());
        let index = self.notes.len();
        let editor = self.load(id, window, cx);
        if editor.is_ok() {
            self.notes.push(Note::new(id, String::new()));
            self.persist();
        }
        self.activate(index, editor, window, cx);
    }

    fn update_title(&mut self, index: usize, editor: &Editor) -> bool {
        let document = editor.engine.document();
        let title = editor
            .rows
            .iter()
            .find(|row| {
                document.node(row.id).is_some_and(|node| {
                    matches!(
                        node.kind(),
                        NodeKind::Heading(kind::Heading {
                            level: kind::HeadingLevel::H1
                        })
                    )
                })
            })
            .map(|row| row.text.split_whitespace().collect::<Vec<_>>().join(" "))
            .unwrap_or_default();

        if self.notes[index].title == title {
            return false;
        }
        self.notes[index].title = title;
        self.persist();
        true
    }

    fn persist(&mut self) {
        let Some(path) = &self.catalog else {
            return;
        };
        let save = || {
            let mut text = String::new();
            for note in &self.notes {
                use std::fmt::Write;
                writeln!(text, "{}\t{}", hex(&note.id), note.title).unwrap();
            }
            fs::create_dir_all(path.parent().unwrap())?;
            save::write_file(path, text.as_bytes())
        };
        self.error = save()
            .err()
            .map(|error| format!("Could not save notes: {error}"));
    }
}

impl Render for Notebook {
    fn render(&mut self, window: &mut Window, cx: &mut Context<Self>) -> impl IntoElement {
        let dark = matches!(
            window.appearance(),
            WindowAppearance::Dark | WindowAppearance::VibrantDark
        );
        let (background, selected, foreground) = if dark {
            (rgb(0x252525), rgb(0x404040), white())
        } else {
            (rgb(0xf5f5f4), rgb(0xe6e6e4), black())
        };
        let sidebar = div()
            .id("notes")
            .w(px(220.))
            .h_full()
            .flex_shrink_0()
            .overflow_y_scroll()
            .bg(background)
            .text_color(foreground)
            .p_3()
            .child(
                div()
                    .id("new-note")
                    .cursor_pointer()
                    .px_2()
                    .py_1()
                    .hover(|style| style.bg(selected))
                    .on_click(cx.listener(|view, _, window, cx| view.create(window, cx)))
                    .child("+ New note"),
            )
            .children(self.error.clone())
            .children(self.open_error.clone())
            .children(self.notes.iter().enumerate().map(|(index, note)| {
                let title = if note.title.is_empty() {
                    "Untitled"
                } else {
                    &note.title
                };
                div()
                    .id(("note", index))
                    .cursor_pointer()
                    .px_2()
                    .py_1()
                    .when(index == self.active && note.editor.is_some(), |row| row.bg(selected))
                    .hover(|style| style.bg(selected))
                    .on_click(cx.listener(move |view, _, window, cx| view.open(index, window, cx)))
                    .child(title.to_owned())
            }));
        div().size_full().flex().child(sidebar).child(
            div()
                .flex_1()
                .min_w_0()
                .h_full()
                .children(self.notes[self.active].editor.as_ref().map(|(editor, _)| editor.clone())),
        )
    }
}

fn hex(bytes: &[u8]) -> String {
    use std::fmt::Write;
    bytes.iter().fold(String::new(), |mut text, byte| {
        write!(text, "{byte:02x}").unwrap();
        text
    })
}

fn read_catalog(path: &Path) -> io::Result<Vec<Note>> {
    let text = match fs::read_to_string(path) {
        Ok(text) => text,
        Err(error) if error.kind() == io::ErrorKind::NotFound => return Ok(Vec::new()),
        Err(error) => return Err(error),
    };
    text.lines()
        .map(|line| {
            let invalid = || io::Error::new(io::ErrorKind::InvalidData, "Invalid note catalog");
            let (key, title) = line.split_once('\t').ok_or_else(invalid)?;
            if key.len() != 32 || !key.is_ascii() {
                return Err(invalid());
            }
            let mut id = [0; 16];
            for (i, byte) in id.iter_mut().enumerate() {
                *byte = u8::from_str_radix(&key[i * 2..i * 2 + 2], 16).map_err(|_| invalid())?;
            }
            Ok(Note::new(id, title.to_owned()))
        })
        .collect()
}
