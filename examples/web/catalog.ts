import { ui } from "./language.js";
import { isNoteId, newId, original } from "./workspace.js";

export type Note = { id: string; title: string; copyLabel?: string; pinned?: boolean };
export type TrashedNote = { note: Note; deletedAt: number; index: number };
type Catalog = { notes: Note[]; trash: TrashedNote[] };

function isNote(value: unknown): value is Note {
  if (!value || typeof value !== "object" || !("id" in value) || !("title" in value)) {
    return false;
  }
  return (
    typeof value.title === "string" &&
    isNoteId(value.id) &&
    (!("pinned" in value) || typeof value.pinned === "boolean") &&
    (!("copyLabel" in value) || typeof value.copyLabel === "string")
  );
}

function isTrashed(value: unknown): value is TrashedNote {
  if (
    !value ||
    typeof value !== "object" ||
    !("note" in value) ||
    !isNote(value.note)
  ) {
    return false;
  }
  return (
    "deletedAt" in value &&
    typeof value.deletedAt === "number" &&
    Number.isFinite(new Date(value.deletedAt).getTime()) &&
    "index" in value &&
    Number.isSafeInteger(value.index)
  );
}

export function blankNote(): Note {
  return { id: newId(), title: "" };
}

export function noteLabel(note: Note) {
  return note.copyLabel ?? (note.title || ui("Untitled"));
}

function legacy(saved: unknown[] | null, seed: Note): Catalog {
  const entries: Note[] = [];
  if (saved) {
    entries.push(...saved.filter(isNote));
  }
  // Older catalogs left the sample implicit until its title changed.
  if (!entries.some(({ id }) => id === original)) {
    entries.unshift(seed);
  }
  return { notes: entries, trash: [] };
}

function parseCatalog(saved: unknown, seed: Note): Catalog {
  if (saved === null || Array.isArray(saved)) {
    return legacy(saved, seed);
  }
  if (
    !saved ||
    typeof saved !== "object" ||
    !("notes" in saved) ||
    !Array.isArray(saved.notes) ||
    !saved.notes.length ||
    !saved.notes.every(isNote)
  ) {
    throw new Error(ui("Could not read the note list in this browser."));
  }
  return { notes: saved.notes, trash: readTrash(saved) };
}

function readTrash(saved: object): TrashedNote[] {
  if (!("trash" in saved)) {
    return [];
  }
  if (!Array.isArray(saved.trash) || !saved.trash.every(isTrashed)) {
    throw new Error(ui("Could not read the notes in Trash."));
  }
  return saved.trash;
}

export function sameEntry(left: TrashedNote, right: TrashedNote) {
  return left.note.id === right.note.id && left.deletedAt === right.deletedAt;
}

export function createCatalog(
  key: string,
  seed: () => Note,
  report: (error: unknown) => void,
) {
  const read = () =>
    parseCatalog(JSON.parse(localStorage.getItem(key) ?? "null"), seed());
  const save = (catalog: Catalog) => localStorage.setItem(key, JSON.stringify(catalog));

  function remove(id: string, keep: boolean) {
    const catalog = read();
    const index = catalog.notes.findIndex((note) => note.id === id);
    if (index < 0) {
      return undefined;
    }
    const [note] = catalog.notes.splice(index, 1);
    const entry = { note, deletedAt: Date.now(), index };
    if (!catalog.notes.length) {
      catalog.notes.push(blankNote());
    }
    if (keep) {
      catalog.trash.unshift(entry);
    }
    save(catalog);
    return entry;
  }
  function take(entry: TrashedNote, restore: boolean) {
    const catalog = read();
    const position = catalog.trash.findIndex((item) => sameEntry(item, entry));
    if (position < 0 || catalog.notes.some((note) => note.id === entry.note.id)) {
      throw new Error(ui("Trash changed in another tab. Reopen Trash and try again."));
    }
    const [current] = catalog.trash.splice(position, 1);
    if (restore) {
      catalog.notes.splice(current.index, 0, current.note);
    }
    save(catalog);
    return current.note;
  }
  return {
    active() {
      return read().notes;
    },
    pin(id: string, enabled: boolean) {
      const catalog = read();
      const note = catalog.notes.find((entry) => entry.id === id);
      if (!note) {
        throw new Error("Note no longer in the notebook");
      }
      if (enabled) {
        note.pinned = true;
      } else {
        delete note.pinned;
      }
      save(catalog);
      return catalog.notes;
    },
    list(): Catalog {
      try {
        return read();
      } catch (error) {
        report(error);
        return { notes: [seed()], trash: [] };
      }
    },
    writeNotes(this: void, notes: Note[]) {
      // Refuse to overwrite unreadable data or recover a trashed note on a late save.
      const { trash } = read();
      const removed = new Set(trash.map((entry) => entry.note.id));
      if (notes.some((note) => removed.has(note.id))) {
        throw new Error(ui("This note was moved to Trash in another tab."));
      }
      save({ notes, trash });
    },
    remove,
    take,
  };
}
export type Notebook = ReturnType<typeof createCatalog>;
