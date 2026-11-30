use super::{Editor, EditorEngine};
use gpui::Context;
use std::fs;
use std::hash::{BuildHasher, RandomState};
use std::io::{self, Write};
use std::path::{Path, PathBuf};

pub(super) struct Draft {
    path: PathBuf,
    _lock: fs::File,
}

impl Draft {
    pub(super) fn for_app() -> io::Result<Self> {
        #[cfg(target_os = "macos")]
        let root = std::env::home_dir().map(|home| home.join("Library/Application Support"));
        #[cfg(target_os = "windows")]
        let root = std::env::var_os("LOCALAPPDATA").map(PathBuf::from);
        #[cfg(not(any(target_os = "macos", target_os = "windows")))]
        let root = std::env::var_os("XDG_DATA_HOME")
            .map(PathBuf::from)
            .filter(|path| path.is_absolute())
            .or_else(|| std::env::home_dir().map(|home| home.join(".local/share")));
        let root = root.ok_or_else(|| io::Error::other("Missing application data directory"))?;
        Self::open(&root.join("Stratalith"))
    }

    pub(super) fn open(directory: &Path) -> io::Result<Self> {
        fs::create_dir_all(directory)?;
        let lock = fs::OpenOptions::new()
            .read(true)
            .write(true)
            .create(true)
            .truncate(false)
            .open(directory.join("draft.lock"))?;
        lock.try_lock().map_err(io::Error::from)?;
        Ok(Self {
            path: directory.join("draft-v1.bin"),
            _lock: lock,
        })
    }

    pub(super) fn restore(&self) -> io::Result<Option<EditorEngine>> {
        match fs::read(&self.path) {
            Ok(bytes) => EditorEngine::from_snapshot(&bytes)
                .map(Some)
                .map_err(|error| io::Error::new(io::ErrorKind::InvalidData, error)),
            Err(error) if error.kind() == io::ErrorKind::NotFound => Ok(None),
            Err(error) => Err(error),
        }
    }

    pub(super) fn save(&self, editor: &EditorEngine) -> io::Result<()> {
        write_file(&self.path, &editor.snapshot())
    }
}

impl Editor {
    pub(super) fn save_markdown(&mut self, cx: &mut Context<Self>) {
        if self.saving {
            return;
        }
        self.finish_composition();
        let markdown = match stratalith::markdown::serialize(self.engine.document()) {
            Ok(markdown) => markdown,
            Err(error) => {
                self.message = Some(error.to_string());
                cx.notify();
                return;
            }
        };

        let directory = std::env::home_dir().unwrap_or_else(|| PathBuf::from("."));
        let path = cx.prompt_for_new_path(&directory, Some("document.md"));
        self.saving = true;
        self.message = None;
        cx.notify();
        cx.spawn(async move |editor, cx| {
            let result: gpui::Result<()> = async {
                if let Some(path) = path.await?? {
                    cx.background_executor()
                        .spawn(async move { write_file(&path, markdown.as_bytes()) })
                        .await?;
                }
                Ok(())
            }
            .await;
            let _ = editor.update(cx, |editor, cx| {
                editor.saving = false;
                if let Err(error) = result {
                    editor.message = Some(format!("Could not save Markdown: {error}"));
                }
                cx.notify();
            });
        })
        .detach();
    }
}

fn write_file(path: &Path, bytes: &[u8]) -> io::Result<()> {
    // Stage beside the destination so a failed write leaves the previous file intact.
    let destination = if path.is_symlink() {
        path.canonicalize()?
    } else {
        path.to_owned()
    };
    let suffix = RandomState::new().hash_one(&destination);
    let temporary = destination.with_file_name(format!(".stratalith-{suffix:x}.tmp"));
    let mut options = fs::OpenOptions::new();
    options.write(true).create_new(true);
    #[cfg(unix)]
    std::os::unix::fs::OpenOptionsExt::mode(&mut options, 0o600);
    let mut file = options.open(&temporary)?;
    let result = (|| {
        match fs::metadata(&destination) {
            Ok(metadata) => file.set_permissions(metadata.permissions())?,
            Err(error) if error.kind() == io::ErrorKind::NotFound => (),
            Err(error) => return Err(error),
        }
        file.write_all(bytes)?;
        file.sync_all()?;
        drop(file);
        fs::rename(&temporary, destination)
    })();
    if result.is_err() {
        let _ = fs::remove_file(temporary);
    }
    result
}

#[cfg(test)]
mod tests {
    #[test]
    fn saving_again_replaces_the_previous_markdown() {
        use super::*;

        let suffix = RandomState::new().hash_one("save test");
        let path = std::env::temp_dir().join(format!("stratalith-{suffix:x}.md"));
        write_file(&path, b"previous and longer contents\n").unwrap();

        write_file(&path, "# 旅の記録\n".as_bytes()).unwrap();

        assert_eq!(fs::read_to_string(&path).unwrap(), "# 旅の記録\n");
        fs::remove_file(path).unwrap();
    }
}
