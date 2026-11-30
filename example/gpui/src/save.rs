use super::Editor;
use gpui::Context;
use std::fs;
use std::hash::{BuildHasher, RandomState};
use std::io::{self, Write};
use std::path::{Path, PathBuf};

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
