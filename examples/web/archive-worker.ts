import { loadMarkdown, versionNodes } from "../../browser/src/wasm.js";
import { type Backup, readBackup } from "./archive.js";

export type CheckedBackup = { backup: Backup } | { error: string };

// Validate a file away from the live editors. Parsing must not fetch images,
// run editor callbacks or publish any notes to the current notebook.
async function check(file: Blob): Promise<CheckedBackup> {
  const backup = await readBackup(file);
  const scratch = await loadMarkdown(new URL("../../stratalith.wasm", import.meta.url));
  for (const note of backup.notes) {
    if (note.snapshot) {
      scratch.restoreDraft(note.snapshot);
      scratch.current();
    }
    for (const version of note.versions) {
      versionNodes(new Uint8Array(await version.content.arrayBuffer()));
    }
  }
  return { backup };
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
