import {
  type MarkdownNode,
  loadMarkdown,
  versionNodes,
} from "../../browser/src/wasm.js";
import { type BackupItem, readBackup } from "./archive.js";
import { blockText } from "./note-text.js";

export type PreviewItem = BackupItem & { excerpt: string };
export type BackupPreview = { created: number; notes: PreviewItem[] };
export type CheckedBackup = { backup: BackupPreview } | { error: string };

function excerpt(nodes: MarkdownNode[], title: string) {
  for (const node of nodes) {
    const line = blockText(node).replace(/\s+/gu, " ").trim();
    if (line && line !== title) {
      return Array.from(line.slice(0, 160)).slice(0, 80).join("");
    }
  }
  return "";
}

// Validate a file away from the live editors. Parsing must not fetch images,
// run editor callbacks or publish any notes to the current notebook.
async function check(file: Blob): Promise<CheckedBackup> {
  const backup = await readBackup(file);
  const scratch = await loadMarkdown(new URL("../../stratalith.wasm", import.meta.url));
  const notes: PreviewItem[] = [];
  for (const note of backup.notes) {
    let summary = "";
    if (note.snapshot) {
      scratch.restoreDraft(note.snapshot);
      summary = excerpt(scratch.current().nodes, note.title);
    }
    for (const version of note.versions) {
      versionNodes(new Uint8Array(await version.content.arrayBuffer()));
    }
    notes.push({ ...note, excerpt: summary });
  }
  return { backup: { created: backup.created, notes } };
}

addEventListener("message", (event: MessageEvent<Blob>) => {
  void check(event.data)
    .then((result) => postMessage(result))
    .catch(() => {
      const error: CheckedBackup = {
        error:
          "Couldn’t read this backup. Choose an intact Stratalith backup up to 128 MB.",
      };
      postMessage(error);
    });
});
