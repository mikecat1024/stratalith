import { isJapanese, local, ui } from "./language.js";
import { type Backup, createBackup } from "./archive.js";
import type { CheckedBackup } from "./archive-worker.js";
import { type Note, type Notebook, blankNote, noteLabel } from "./catalog.js";
import { type ArchivedDraft, addDrafts, deleteDraft } from "./draft.js";
import { buttonById, dialogById, elementById } from "./elements.js";
import { download } from "./files.js";

const open = buttonById("device");
const dialog = dialogById("storage-dialog");
const close = buttonById("storage-close");
const save = buttonById("backup-save");
const choose = buttonById("backup-pick");
const add = buttonById("backup-add");
const back = buttonById("backup-back");
const message = elementById("backup-status");
const preview = elementById("backup-preview");
const options = elementById("backup-options");
const items = elementById("backup-items");

function status(text: string, error = false) {
  message.textContent = ui(text);
  message.toggleAttribute("data-error", error);
}

function busy(working: boolean) {
  for (const button of [save, choose, add, back, close]) {
    button.disabled = working;
  }
}

function noteCount(count: number) {
  if (isJapanese) {
    return `ノート${count}件`;
  }
  if (count === 1) {
    return "1 note";
  }
  return count + " notes";
}

function previewBackup(backup: Backup) {
  options.hidden = true;
  preview.hidden = false;
  elementById("backup-count").textContent = local(
    noteCount(backup.notes.length) + " in this backup",
    "復元する" + noteCount(backup.notes.length),
  );
  elementById("backup-date").textContent = new Date(backup.created).toLocaleString(
    document.documentElement.lang,
    { dateStyle: "long", timeStyle: "short" },
  );
  items.replaceChildren(
    ...backup.notes.map((note) => {
      const row = document.createElement("li");
      row.textContent = note.copyLabel ?? (note.title || ui("Untitled"));
      return row;
    }),
  );
  back.focus();
}

function assignLabels(existing: Note[], notes: Note[]) {
  const used = new Set(existing.map(noteLabel));
  for (const note of notes) {
    const label = noteLabel(note);
    let next = label;
    for (let number = 1; used.has(next); number++) {
      next = local(`${label} (restored ${number})`, `${label}（復元 ${number}）`);
    }
    if (next !== label) {
      note.copyLabel = next;
    }
    used.add(next);
  }
}

async function restore(catalog: Notebook, backup: Backup) {
  const copies = new Map<string, ArchivedDraft>();
  const notes = backup.notes.map((item) => {
    const note = blankNote();
    note.title = item.title;
    if (item.copyLabel) {
      note.copyLabel = item.copyLabel;
    }
    if (item.pinned) {
      note.pinned = true;
    }
    copies.set(note.id, item);
    return note;
  });
  await addDrafts(copies);
  try {
    const existing = catalog.active();
    assignLabels(existing, notes);
    catalog.writeNotes([...existing, ...notes]);
  } catch (error) {
    await Promise.all([...copies.keys()].map((id) => deleteDraft(id)));
    throw error;
  }
  return notes;
}

async function saveNotes(catalog: Notebook, ready: () => boolean) {
  if (!ready()) {
    status(
      ui("Some changes haven’t been saved. Check the save status before backing up."),
      true,
    );
    return;
  }
  busy(true);
  status(ui("Preparing backup…"));
  try {
    const entries = catalog.active();
    const backup = await createBackup(entries);
    const day = new Date().toISOString().slice(0, 10);
    download(backup, "Stratalith-" + day + ".stratalith");
    status(ui("Download started. Check your downloads before clearing site data."));
  } catch (error) {
    if (error instanceof Error) {
      status(error.message, true);
    } else {
      status(ui("Couldn’t prepare the backup."), true);
    }
  } finally {
    busy(false);
  }
}

function inspect(file: File, onRead: (backup: Backup) => void) {
  const worker = new Worker(new URL("./archive-worker.js", import.meta.url), {
    type: "module",
  });
  const done = () => {
    worker.terminate();
    dialog.removeEventListener("close", done);
    choose.disabled = false;
    save.disabled = false;
    status("");
  };
  dialog.addEventListener("close", done);
  worker.addEventListener("message", (event: MessageEvent<CheckedBackup>) => {
    done();
    if ("error" in event.data) {
      status(event.data.error, true);
    } else {
      onRead(event.data.backup);
    }
  });
  worker.addEventListener("error", () => {
    done();
    status(ui("Couldn’t check this backup. Try opening it again."), true);
  });
  choose.disabled = true;
  save.disabled = true;
  status(ui("Checking the backup…"));
  worker.postMessage(file, []);
}

export function setupBackup(
  catalog: Notebook,
  ready: () => boolean,
  reopen: (note: Note) => void,
) {
  const input = elementById("backup-file");
  if (!(input instanceof HTMLInputElement)) {
    throw new Error("Missing backup picker");
  }
  let selected: Backup | undefined;
  let timer = 0;
  const reset = () => {
    selected = undefined;
    preview.hidden = true;
    options.hidden = false;
    items.replaceChildren();
    status("");
  };
  const addNotes = async (backup: Backup) => {
    busy(true);
    status(ui("Restoring notes…"));
    try {
      const notes = await restore(catalog, backup);
      dialog.close();
      reopen(notes[0]);
      const notice = elementById("backup-finished");
      notice.textContent = local(
        "Restored " + noteCount(notes.length),
        noteCount(notes.length) + "を復元しました",
      );
      notice.hidden = false;
      window.clearTimeout(timer);
      timer = window.setTimeout(() => {
        notice.hidden = true;
      }, 5000);
    } catch {
      status(
        ui(
          "Couldn’t restore the notes. Check the free space on this device and try again.",
        ),
        true,
      );
    } finally {
      busy(false);
    }
  };
  open.disabled = false;
  open.addEventListener("click", () => {
    const count = noteCount(catalog.list().notes.length);
    elementById("storage-count").textContent = local(
      count + " on this device",
      "この端末の" + count,
    );
    dialog.showModal();
  });
  dialog.addEventListener("cancel", (event) => {
    if (close.disabled) {
      event.preventDefault();
    }
  });
  dialog.addEventListener("close", reset);
  save.addEventListener("click", () => {
    void saveNotes(catalog, ready);
  });
  choose.addEventListener("click", () => input.click());
  input.addEventListener("change", () => {
    const file = input.files?.[0];
    input.value = "";
    if (!file || !dialog.open) {
      return;
    }
    inspect(file, (backup) => {
      selected = backup;
      previewBackup(backup);
    });
  });
  back.addEventListener("click", () => {
    reset();
    choose.focus();
  });
  add.addEventListener("click", () => {
    if (selected) {
      void addNotes(selected);
    }
  });
}
