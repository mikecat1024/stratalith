import { issue, local, ui } from "./language.js";
import type { NamedVersion, NamedVersions } from "./draft.js";
import { buttonById, elementById } from "./elements.js";

const container = elementById("version-dialog");
const nameInput = elementById("version-name");
const sourceInput = elementById("version-source");
if (
  !(container instanceof HTMLDialogElement) ||
  !(nameInput instanceof HTMLInputElement) ||
  !(sourceInput instanceof HTMLSelectElement)
) {
  throw new Error("Missing version form");
}
const dialog = container;
const label = nameInput;
const source = sourceInput;
const heading = elementById("version-heading");
const description = elementById("version-description");
const errorLabel = elementById("version-error");
const cancel = buttonById("version-cancel");
const confirm = buttonById("version-confirm");

type Action = {
  versions: NamedVersions;
  saved(version: NamedVersion | undefined): void;
} & (
  | {
      mode: "add";
      current(): Uint8Array;
      earlier?: { index: number; content: Uint8Array };
    }
  | {
      mode: "remove";
      selected: NamedVersion;
    }
);

let action: Action | undefined;

function setPending(pending: boolean) {
  label.disabled = pending || !!label.hidden;
  source.disabled = pending || !!source.hidden;
  cancel.disabled = pending;
  confirm.disabled = pending || (!label.hidden && !label.value.trim());
}

export function closeVersionDialog() {
  action = undefined;
  dialog.close();
  label.value = "";
}

export function openVersionDialog(request: Action) {
  action = request;
  errorLabel.hidden = true;
  label.value = "";
  label.hidden = request.mode === "remove";
  source.hidden = true;
  if (request.mode === "add") {
    heading.textContent = ui("Save a named version");
    description.textContent = ui(
      "Save the current note in this browser so you can return to it later.",
    );
    source.replaceChildren(new Option(ui("Current note"), "current"));
    if (request.earlier) {
      description.textContent = ui("Choose which version to keep in this browser.");
      source.hidden = false;
      source.add(
        new Option(
          local(
            `Revision ${request.earlier.index} · Viewing now`,
            `履歴 ${request.earlier.index}（表示中）`,
          ),
          "earlier",
        ),
      );
    }
    confirm.textContent = ui("Save");
  } else {
    heading.textContent = ui("Delete named version?");
    description.textContent = local(
      `Delete “${request.selected.name}” from this browser? Your note and its edit history will stay intact.`,
      `「${request.selected.name}」をこのブラウザから削除しますか？ ノートと編集履歴は残ります。`,
    );
    confirm.textContent = ui("Delete");
  }
  setPending(false);
  dialog.showModal();
  if (request.mode === "remove") {
    cancel.focus();
  }
}

async function submit(request: Action) {
  setPending(true);
  errorLabel.hidden = true;
  try {
    let version;
    if (request.mode === "add") {
      let tree;
      if (source.value === "earlier" && request.earlier) {
        tree = request.earlier.content;
      } else {
        tree = request.current();
      }
      version = await request.versions.add(label.value, tree);
    } else {
      await request.versions.remove(request.selected);
    }
    if (action === request) {
      closeVersionDialog();
      request.saved(version);
    }
  } catch (error) {
    if (action === request) {
      errorLabel.textContent = issue(error);
      errorLabel.hidden = false;
      setPending(false);
    }
  }
}

elementById("version-form").addEventListener("submit", (event) => {
  event.preventDefault();
  if (action && !confirm.disabled) {
    void submit(action);
  }
});
label.addEventListener("input", () => setPending(false));
cancel.addEventListener("click", closeVersionDialog);
dialog.addEventListener("cancel", (event) => {
  event.preventDefault();
  if (!cancel.disabled) {
    closeVersionDialog();
  }
});
