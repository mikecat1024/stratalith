import {
  type DocumentSelection,
  EditCommand,
  type Markdown,
} from "../../browser/src/index.js";

// Reloading one tab should not take it to the note open in a different tab.
function load(key: string) {
  try {
    return sessionStorage.getItem(key) ?? localStorage.getItem(key);
  } catch {
    return null;
  }
}

function store(key: string, value: string) {
  try {
    sessionStorage.setItem(key, value);
    localStorage.setItem(key, value);
  } catch {
    // A full or disabled storage area must not interrupt editing or autosave.
  }
}

export function lastNote(catalog: string) {
  return load(`stratalith-last:${catalog}`);
}

export function rememberNote(catalog: string, id: string) {
  store(`stratalith-last:${catalog}`, id);
}

export function forgetPosition(id: string) {
  const key = `stratalith-position:${id}`;
  try {
    sessionStorage.removeItem(key);
    localStorage.removeItem(key);
  } catch {
    // A deleted note is no longer in the catalog.
  }
}

type Position = {
  revision: number;
  selection: DocumentSelection;
  block: number;
  top: number;
};

function validPosition(value: unknown, revision: number): value is Position {
  if (!value || typeof value !== "object" || !("revision" in value)) {
    return false;
  }
  if (value.revision !== revision || !("block" in value) || !("top" in value)) {
    return false;
  }
  if (!Number.isSafeInteger(value.block) || !Number.isFinite(value.top)) {
    return false;
  }
  return "selection" in value && validSelection(value.selection);
}

function validSelection(value: unknown): value is DocumentSelection {
  return (
    Array.isArray(value) &&
    value.length === 5 &&
    value.every(
      (part: unknown) =>
        typeof part === "number" &&
        Number.isInteger(part) &&
        part >= 0 &&
        part <= 0xffff_ffff,
    )
  );
}

export function resumePosition(id: string, revision: number, markdown: Markdown) {
  try {
    const saved: unknown = JSON.parse(load(`stratalith-position:${id}`) ?? "null");
    if (validPosition(saved, revision)) {
      markdown.edit(EditCommand.SetSelection, saved.selection);
      return saved;
    }
  } catch {
    // The draft has its own caret if the saved reading position is invalid.
  }
  return undefined;
}

// Anchor the viewport to a paragraph so text wrapping above it can change.
export function rememberPosition(
  id: string,
  editor: HTMLElement,
  revision: number | undefined,
  selection: DocumentSelection,
) {
  const blocks = editor.children;
  if (!blocks.length) {
    return undefined;
  }
  const edge = document.querySelector("header")?.getBoundingClientRect().bottom ?? 0;
  let block = 0;
  let end = blocks.length - 1;
  while (block < end) {
    const mid = Math.floor((block + end) / 2);
    if (blocks[mid].getBoundingClientRect().bottom <= edge) {
      block = mid + 1;
    } else {
      end = mid;
    }
  }
  const top = blocks[block].getBoundingClientRect().top;
  if (revision !== undefined) {
    store(
      `stratalith-position:${id}`,
      JSON.stringify({ revision, selection, block, top }),
    );
  }
  return { block, top };
}

export function restoreScroll(
  editor: HTMLElement,
  position?: Pick<Position, "block" | "top">,
) {
  const block = position && editor.children[position.block];
  if (block) {
    window.scrollBy(0, block.getBoundingClientRect().top - position.top);
  } else {
    window.scrollTo(0, 0);
  }
}
