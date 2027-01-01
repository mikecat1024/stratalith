import { buttonById, dialogById, elementById } from "./elements.js";
import { type NoteFile, downloadNote, noteFile } from "./files.js";
import { local } from "./language.js";
import type { HistoryPage } from "./history.js";

export type Snapshot = { version: Uint8Array; blocks: number };
export type KeepCopy = (snapshot: Snapshot) => Promise<boolean>;
interface Copy extends NoteFile {
  name: string;
  snapshot?: Snapshot;
}

// Copy the visible tree only. No connection or writer to the removed note survives.
function capture(page: HistoryPage, name: string, fallback: string): Copy {
  const copy: Copy = { name, ...noteFile(page.markdown, () => fallback) };
  try {
    copy.snapshot = {
      version: page.markdown.version(),
      blocks: page.markdown.current().nodes.length,
    };
  } catch {
    // A plain-text download is still available if the snapshot cannot be encoded.
  }
  return copy;
}

export function setupRemoved(keep: KeepCopy, changed: () => void) {
  const copies: Copy[] = [];
  const dialog = dialogById("removed-dialog");
  const message = elementById("removed-message");
  const save = buttonById("removed-save");
  const file = buttonById("removed-download");
  const discard = buttonById("removed-discard");
  const actions = elementById("removed-actions");
  const confirm = elementById("removed-confirm");
  const close = buttonById("removed-close");

  const prepare = () => {
    const copy = copies[0];
    actions.hidden = false;
    confirm.hidden = true;
    save.hidden = !copy.snapshot;
    file.textContent = local("Download Markdown", "Markdownで書き出す");
    if (copy.format === "text") {
      file.textContent = local("Download text", "テキストで書き出す");
    }
    message.textContent = "";
    if (copy.format === "source") {
      message.textContent = local(
        "Formatting may change when you reopen the downloaded Markdown.",
        "書き出したMarkdownを開き直すと、書式の一部が変わる場合があります。",
      );
    }
    elementById("removed-name").textContent = copy.name;
    elementById("removed-preview").textContent = copy.text;
  };
  const finish = () => {
    copies.shift();
    dialog.close();
    elementById("removed-name").textContent = "";
    elementById("removed-preview").textContent = "";
    changed();
  };
  const store = async () => {
    const { snapshot } = copies[0];
    if (!snapshot || save.disabled) {
      return;
    }
    close.disabled = true;
    discard.disabled = true;
    save.disabled = true;
    const saved = await keep(snapshot).catch(() => false);
    close.disabled = false;
    discard.disabled = false;
    save.disabled = false;
    if (saved) {
      finish();
      return;
    }
    message.textContent = local(
      "Couldn’t save a copy. Free up space and retry, or download the draft.",
      "コピーを保存できません。空き容量を確保して再試行するか、原稿を書き出してください。",
    );
  };
  save.addEventListener("click", () => void store());
  file.addEventListener("click", () => downloadNote(copies[0].name, copies[0]));
  discard.addEventListener("click", () => {
    actions.hidden = true;
    confirm.hidden = false;
    buttonById("removed-cancel").focus();
  });
  buttonById("removed-cancel").addEventListener("click", () => {
    prepare();
    close.focus();
  });
  buttonById("removed-forget").addEventListener("click", finish);
  dialog.addEventListener("cancel", (event) => {
    if (close.disabled) {
      event.preventDefault();
    }
  });
  return {
    has: () => copies.length > 0,
    add(page: HistoryPage, name: string, fallback: string) {
      copies.push(capture(page, name, fallback));
    },
    open() {
      if (copies.length) {
        prepare();
        dialog.showModal();
      }
    },
  };
}
