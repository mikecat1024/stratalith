import { ui } from "./language.js";
import { buttonById, elementById } from "./elements.js";

const root = document.documentElement;
const notice = elementById("display-error");
const art = elementById("cover");
const controls = elementById("display-dialog");
const wide = input("wide-page");
const show = input("show-cover");

function input(id: string) {
  const element = elementById(id);
  if (!(element instanceof HTMLInputElement)) {
    throw new Error(`Expected an input for #${id}`);
  }
  return element;
}

function setting(name: string) {
  try {
    return localStorage.getItem("stratalith-appearance:" + name);
  } catch {
    return null;
  }
}

function persist(name: string, value: string) {
  try {
    localStorage.setItem("stratalith-appearance:" + name, value);
  } catch {
    notice.hidden = false;
    notice.textContent = ui("This browser could not save your preferences.");
  }
}

function apply() {
  for (const radio of controls.querySelectorAll<HTMLInputElement>(
    "input[type=radio]:checked",
  )) {
    root.dataset[radio.name] = radio.value;
  }
  root.toggleAttribute("data-wide", wide.checked);
  art.hidden = !show.checked || !elementById("source").hidden;
}

export function initializeAppearance() {
  const defaults = new Map([
    ["face", "book"],
    ["scale", "normal"],
    ["scheme", "auto"],
  ]);
  for (const [name, initial] of defaults) {
    const choices = Array.from(
      controls.querySelectorAll<HTMLInputElement>(`input[name="${name}"]`),
    );
    const saved = setting(name);
    for (const choice of choices) {
      choice.checked = choice.value === initial;
    }
    const selected = choices.find((item) => item.value === saved);
    if (selected) {
      selected.checked = true;
    }
  }
  wide.checked = setting("wide") === "true";
  apply();
}

export function pageAppearance(draftId: string, sample: boolean) {
  const key = "cover:" + draftId;
  const value = setting(key);
  show.name = key;
  show.checked = value === "true" || (value === null && sample);
  apply();
}

export function forgetAppearance(draftId: string) {
  try {
    localStorage.removeItem("stratalith-appearance:cover:" + draftId);
  } catch {
    // Removing view preferences is independent of deleting the draft.
  }
}

controls.addEventListener("change", (event) => {
  const choice = event.target;
  if (!(choice instanceof HTMLInputElement)) {
    return;
  }
  if (choice === wide) {
    persist("wide", String(wide.checked));
  } else if (choice === show) {
    persist(show.name, String(show.checked));
  } else {
    persist(choice.name, choice.value);
  }
  apply();
});

export function writingTools(
  search: HTMLInputElement,
  openSidebar: () => void,
  resume: () => void,
) {
  initializeAppearance();
  buttonById("cover-hide").addEventListener("click", () => {
    show.checked = false;
    persist(show.name, "false");
    apply();
    resume();
  });
  const mac = /Mac|iPhone|iPad/u.test(navigator.platform);
  let mod = "Ctrl ";
  let create = "Ctrl Alt N";
  if (mac) {
    mod = "⌘ ";
    create = "⌥ ⌘ N";
  }
  elementById("search-key").textContent = mod + "K";
  elementById("new-key").textContent = create;
  elementById("guide-search").textContent = mod + "K";
  elementById("import-key").textContent = mod + "O";
  elementById("guide-new").textContent = create;
  elementById("guide-export").textContent = mod + "S";
  elementById("guide-undo").textContent = mod + "Z";
  for (const [name, key] of [
    ["bold", "B"],
    ["italic", "I"],
    ["link", "K"],
    ["code", "E"],
  ]) {
    const button = buttonById("format-" + name);
    button.title = button.getAttribute("aria-label") + " · " + mod + key;
    elementById("guide-" + name).textContent = mod + key;
  }
  elementById("guide-key").textContent = mod + "/";

  for (const id of ["display", "guide"]) {
    const dialog = elementById(id + "-dialog");
    if (!(dialog instanceof HTMLDialogElement)) {
      throw new Error(`Missing ${id} dialog`);
    }
    buttonById(id + "-open").addEventListener("click", () => dialog.showModal());
    dialog.addEventListener("close", resume);
  }

  document.addEventListener("keydown", (event) => {
    if (!shortcutAllowed(event)) {
      return;
    }
    if (event.altKey) {
      if (event.code === "KeyN" && !event.getModifierState("AltGraph")) {
        event.preventDefault();
        if (!event.repeat) {
          buttonById("new-note").click();
        }
      }
      return;
    }
    if (event.code === "KeyK") {
      event.preventDefault();
      openSidebar();
      search.select();
      search.focus();
    } else if (event.code === "Slash") {
      event.preventDefault();
      buttonById("guide-open").click();
    }
  });
}

function shortcutAllowed(event: KeyboardEvent) {
  return (
    (event.ctrlKey || event.metaKey) &&
    !event.shiftKey &&
    !event.isComposing &&
    !event.defaultPrevented &&
    !document.querySelector("dialog[open]")
  );
}
