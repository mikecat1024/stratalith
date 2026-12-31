import { buttonById, dialogById, elementById } from "./elements.js";
import { download, filename } from "./files.js";
import { local } from "./language.js";
import type { HistoryPage } from "./history.js";

export type Snapshot = { version: Uint8Array; blocks: number };
export type KeepCopy = (snapshot: Snapshot) => Promise<boolean>;
interface Copy {
  name: string;
  text: string;
  snapshot?: Snapshot;
  exact: boolean;
}

// Copy the visible tree only. No connection or writer to the removed note survives.
function capture(page: HistoryPage, name: string, fallback: string): Copy {
  const copy: Copy = { name, text: fallback, exact: false };
  try {
    copy.snapshot = {
      version: page.markdown.version(),
      blocks: page.markdown.current().nodes.length,
    };
  } catch {
    // A plain-text download is still available if the snapshot cannot be encoded.
  }
  try {
    copy.text = page.markdown.toMarkdown();
    copy.exact = true;
  } catch {
    // Preserve unfinished paragraphs in the snapshot even when Markdown would lose them.
  }
  return copy;
}

function downloadCopy(copy: Copy) {
  let name = filename(copy.name);
  if (!copy.exact) {
    name = name.slice(0, -3) + ".txt";
  }
  download(new Blob([copy.text], { type: "text/plain;charset=utf-8" }), name);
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
    if (!copy.exact) {
      file.textContent = local("Download text", "テキストで書き出す");
    }
    message.textContent = "";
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
  file.addEventListener("click", () => downloadCopy(copies[0]));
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
