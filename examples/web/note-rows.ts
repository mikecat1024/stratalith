import { type Note, noteLabel } from "./catalog.js";
import { elementById } from "./elements.js";
import { ui } from "./language.js";

interface Actions {
  select(note: Note, block?: string): void;
  remove(note: Note): void;
  pin(id: string, enabled: boolean): void;
}

function moveList(container: HTMLElement, row: HTMLElement) {
  if (container.scrollHeight <= container.clientHeight) {
    return;
  }
  const bounds = container.getBoundingClientRect();
  const box = row.getBoundingClientRect();
  if (box.top < bounds.top) {
    container.scrollBy(0, -Math.ceil(bounds.top - box.top));
  } else if (box.bottom > bounds.bottom) {
    container.scrollBy(0, Math.ceil(box.bottom - bounds.bottom));
  }
}

// scrollIntoView would also move the manuscript behind the sidebar.
export function revealNote(id: string, focusPin = false) {
  const row = document.getElementById("note-" + id)?.closest<HTMLElement>(".note-row");
  if (!row?.getClientRects().length) {
    return;
  }
  if (focusPin) {
    row.querySelector<HTMLButtonElement>(".pin-note")?.focus({ preventScroll: true });
  }
  moveList(elementById("notes"), row);
  moveList(elementById("sidebar"), row);
}

function pinButton(note: Note, label: string, actions: Actions) {
  const pin = document.createElement("button");
  pin.type = "button";
  pin.className = "pin-note";
  pin.title = ui("Pin note");
  pin.setAttribute("aria-label", pin.title);
  pin.setAttribute("aria-describedby", label);
  pin.setAttribute("aria-pressed", String(!!note.pinned));
  if (note.pinned) {
    pin.title = ui("Unpin note");
  }
  pin.innerHTML = '<svg aria-hidden="true"><use href="#pin"/></svg>';
  pin.addEventListener("click", () => actions.pin(note.id, !note.pinned));
  return pin;
}

function removeButton(note: Note, label: string, actions: Actions) {
  const remove = document.createElement("button");
  remove.type = "button";
  remove.className = "delete-note";
  remove.title = ui("Delete note");
  remove.setAttribute("aria-label", remove.title);
  remove.setAttribute("aria-describedby", label);
  remove.setAttribute("aria-haspopup", "dialog");
  remove.innerHTML = '<svg aria-hidden="true"><use href="#trash"/></svg>';
  remove.addEventListener("click", () => actions.remove(note));
  return remove;
}

export function noteRow(
  note: Note,
  draftId: string,
  selected: string,
  actions: Actions,
) {
  const row = document.createElement("div");
  row.className = "note-row";
  row.dataset.draft = draftId;
  const button = document.createElement("button");
  button.type = "button";
  const label = document.createElement("span");
  label.className = "note-name";
  label.id = "note-" + note.id;
  label.textContent = noteLabel(note);
  button.title = label.textContent;
  button.innerHTML = '<svg aria-hidden="true"><use href="#file"/></svg>';
  button.setAttribute("aria-labelledby", label.id);
  const text = document.createElement("span");
  text.className = "note-text";
  text.append(label);
  button.append(text);
  if (note.id === selected) {
    button.setAttribute("aria-current", "page");
    elementById("title").textContent = label.textContent;
    document.title = label.textContent + " · Stratalith";
  }
  button.addEventListener("click", () => actions.select(note, row.dataset.block));
  row.append(
    button,
    pinButton(note, label.id, actions),
    removeButton(note, label.id, actions),
  );
  return row;
}
