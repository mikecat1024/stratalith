import { issue, ui } from "./language.js";
import {
  type Note,
  type Notebook,
  type TrashedNote,
  noteLabel,
  sameEntry,
} from "./catalog.js";
import { buttonById, dialogById, elementById } from "./elements.js";
import { deleteDraft } from "./draft.js";
import { forgetAppearance } from "./appearance.js";
import { forgetPosition } from "./resume.js";

const panel = dialogById("trash-dialog");
const confirm = dialogById("purge-dialog");
const open = buttonById("trash-open");
const purge = buttonById("purge-confirm");
const cancel = buttonById("purge-cancel");
const message = elementById("trash-message");
const toast = elementById("trash-notice");

function trashRow(entry: TrashedNote, restore: () => void, discard: () => void) {
  const row = document.createElement("li");
  const summary = document.createElement("div");
  const label = document.createElement("strong");
  label.textContent = noteLabel(entry.note);
  label.title = label.textContent;
  label.id = "deleted-" + entry.note.id;
  const when = document.createElement("time");
  const date = new Date(entry.deletedAt);
  when.dateTime = date.toISOString();
  when.textContent = date.toLocaleString(document.documentElement.lang, {
    dateStyle: "medium",
    timeStyle: "short",
  });
  summary.append(label, when);
  const bringBack = document.createElement("button");
  bringBack.textContent = ui("Restore");
  bringBack.setAttribute("aria-describedby", label.id);
  bringBack.addEventListener("click", restore);
  const remove = document.createElement("button");
  remove.title = ui("Delete forever");
  remove.setAttribute("aria-describedby", label.id);
  remove.setAttribute("aria-label", remove.title);
  remove.setAttribute("aria-haspopup", "dialog");
  remove.className = "danger";
  remove.innerHTML = '<svg aria-hidden="true"><use href="#trash"/></svg>';
  remove.addEventListener("click", discard);
  row.append(summary, bringBack, remove);
  return row;
}

function failure(error: unknown) {
  message.textContent = issue(error);
  if (!panel.open) {
    panel.showModal();
  }
}

export function setupTrash(
  catalog: Notebook,
  available: () => boolean,
  reopen: (note: Note) => void,
) {
  let pending: TrashedNote | undefined;
  let latest: TrashedNote | undefined;
  let timer = 0;
  const dismiss = () => {
    latest = undefined;
    toast.hidden = true;
    window.clearTimeout(timer);
  };
  const restore = (entry: TrashedNote) => {
    if (!available()) {
      return;
    }
    try {
      const note = catalog.take(entry, true);
      panel.close();
      dismiss();
      reopen(note);
    } catch (error) {
      failure(error);
    }
  };
  const ask = (entry: TrashedNote) => {
    pending = entry;
    elementById("purge-name").textContent = noteLabel(entry.note);
    confirm.showModal();
  };
  const render = () => {
    const { trash } = catalog.list();
    if (latest && !trash.some((entry) => latest && sameEntry(entry, latest))) {
      dismiss();
    }
    if (pending && !trash.some((entry) => pending && sameEntry(entry, pending))) {
      confirm.close();
    }
    elementById("trash-count").textContent = String(trash.length || "");
    if (!panel.open) {
      return;
    }
    elementById("trash-empty").hidden = trash.length > 0;
    elementById("trash-list").replaceChildren(
      ...trash.map((entry) =>
        trashRow(
          entry,
          () => restore(entry),
          () => ask(entry),
        ),
      ),
    );
  };
  const erase = async (entry: TrashedNote) => {
    purge.disabled = true;
    cancel.disabled = true;
    try {
      // Deletion and restoration both recheck the exact trash entry. If
      // another tab restored it, the IndexedDB transaction rolls back.
      await deleteDraft(entry.note.id, () => catalog.take(entry, false));
      forgetAppearance(entry.note.id);
      forgetPosition(entry.note.id);
      message.textContent = "";
    } catch (error) {
      failure(error);
    } finally {
      purge.disabled = false;
      cancel.disabled = false;
      confirm.close();
      render();
      buttonById("trash-close").focus();
    }
  };
  open.hidden = false;
  open.addEventListener("click", () => {
    dismiss();
    message.textContent = "";
    panel.showModal();
    render();
  });
  confirm.addEventListener("cancel", (event) => {
    if (purge.disabled) {
      event.preventDefault();
    }
  });
  cancel.addEventListener("click", () => confirm.close());
  confirm.addEventListener("close", () => {
    pending = undefined;
    elementById("purge-name").textContent = "";
  });
  purge.addEventListener("click", () => {
    if (pending) {
      void erase(pending);
    }
  });
  buttonById("undo-trash").addEventListener("click", () => {
    if (latest) {
      restore(latest);
    }
  });
  const delay = () => {
    window.clearTimeout(timer);
    timer = window.setTimeout(dismiss, 8000);
  };
  toast.addEventListener("focusin", () => window.clearTimeout(timer));
  toast.addEventListener("focusout", delay);
  render();
  return {
    render,
    notify(entry: TrashedNote) {
      latest = entry;
      toast.hidden = false;
      delay();
    },
  };
}
