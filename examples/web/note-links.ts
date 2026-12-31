import { type Note, type Notebook, blankNote, noteLabel } from "./catalog.js";
import { buttonById, dialogById, elementById } from "./elements.js";
import { issue, local } from "./language.js";

type Options = {
  notebook: Notebook;
  canCreate: boolean;
  current(): string | undefined;
  navigate(note: Note, heading?: string): Promise<void>;
  resume(): void;
};

const panel = dialogById("linked-dialog");
const title = elementById("linked-title");
const description = elementById("linked-detail");
const create = buttonById("linked-create");
const choices = elementById("linked-choices");
const back = buttonById("linked-back");
const trash = buttonById("linked-trash");

function normalized(text: string) {
  return text.normalize("NFKC").trim().replace(/\s+/gu, " ").toLowerCase();
}

function findDestination(label: string, notebook: Notebook) {
  const key = normalized(label);
  const matches = (note: Note) => normalized(noteLabel(note)) === key;
  const catalog = notebook.list();
  const notes = catalog.notes.filter(matches);
  const deleted = catalog.trash.some((entry) => matches(entry.note));
  return { notes, deleted, order: catalog.notes };
}

function choiceButton(note: Note, index: number, current: boolean) {
  const button = document.createElement("button");
  button.type = "button";
  const name = document.createElement("span");
  name.textContent = noteLabel(note);
  const position = document.createElement("small");
  position.textContent = local("Note " + index, index + "件目");
  if (current) {
    position.textContent = local("Current note", "このノート");
    button.disabled = true;
  }
  button.append(name, position);
  return button;
}

function updateBack(previous: Note | undefined) {
  back.hidden = !previous;
  if (previous) {
    const name = noteLabel(previous);
    back.title = local("Back to " + name, "「" + name + "」に戻る");
    back.setAttribute("aria-label", back.title);
  }
}

function missingLink(canCreate: boolean, deleted: boolean, tooLong: boolean) {
  trash.hidden = !deleted;
  create.hidden = !canCreate || tooLong;
  if (!canCreate) {
    return local(
      "There’s no note with this title in this demo.",
      "このデモには、同じタイトルのノートがありません。",
    );
  }
  if (tooLong) {
    return local(
      "Use a title of 80 characters or fewer in the link.",
      "リンクのタイトルを80文字以内にしてください。",
    );
  }
  if (deleted) {
    return local(
      "A note with this title is in Trash. You can restore it or create another note.",
      "同じタイトルのノートがゴミ箱にあります。復元するか、新しく作成できます。",
    );
  }
  return local(
    "Create a note with this title? You can come back here with the back arrow.",
    "このタイトルでノートを作成しますか？ 左上の矢印でここに戻れます。",
  );
}

function link(target: EventTarget | null) {
  if (
    target instanceof HTMLElement &&
    target.closest("#editor") &&
    target.dataset.extensionInline === "example.wiki"
  ) {
    return target;
  }
  return undefined;
}
function bindLinks(follow: (label: string) => void) {
  document.addEventListener("mousedown", (event) => {
    if (event.button === 0 && !event.shiftKey && link(event.target)) {
      // Leave the writer's selection intact for the return trip.
      event.preventDefault();
    }
  });
  document.addEventListener("click", (event) => {
    const element = link(event.target);
    if (element && !document.querySelector("dialog[open]")) {
      event.preventDefault();
      follow(element.textContent);
    }
  });
  document.addEventListener(
    "keydown",
    (event) => {
      const element = link(event.target);
      if (!element || event.isComposing) {
        return;
      }
      event.stopPropagation();
      if (event.key === "Enter" || event.key === " ") {
        event.preventDefault();
        follow(element.textContent);
      }
    },
    true,
  );
}

export function setupNoteLinks(options: Options) {
  let trail: string[] = [];
  let last: string | undefined;
  let navigating = false;
  let pending = "";
  const visit = async (note: Note, heading?: string, returning = false) => {
    const from = options.current();
    if (navigating || !from) {
      return;
    }
    navigating = true;
    try {
      await options.navigate(note, heading);
      if (options.current() !== note.id) {
        return;
      }
      if (returning) {
        trail.pop();
      } else {
        trail.push(from);
      }
      last = note.id;
      panel.close();
      refresh(options.notebook.list().notes, last);
    } catch (error) {
      description.textContent = issue(error);
      if (!panel.open) {
        panel.showModal();
      }
    } finally {
      navigating = false;
    }
  };
  const refresh = (notes: Note[], selected: string) => {
    if (last !== selected && !navigating) {
      trail = [];
      panel.close();
      last = selected;
    }
    const present = new Map(notes.map((note) => [note.id, note]));
    trail = trail.filter((id) => present.has(id)).slice(-50);
    updateBack(present.get(trail.at(-1) ?? ""));
    if (panel.open && !navigating) {
      if (!present.has(selected)) {
        panel.close();
        return;
      }
      describe(pending, selected, findDestination(pending, options.notebook));
    }
  };
  const follow = (raw: string, confirmed = false) => {
    const current = options.current();
    if (navigating || !current) {
      return;
    }
    const label = raw.trim().replace(/\s+/gu, " ");
    const destination = findDestination(label, options.notebook);
    const { notes } = destination;
    if (notes.length === 1 && notes[0].id !== current) {
      void visit(notes[0]);
      return;
    }
    const tooLong = Array.from(label).length > 80;
    if (!notes.length && confirmed && options.canCreate && !tooLong) {
      void visit(blankNote(), label);
      return;
    }
    describe(label, current, destination);
  };
  const describe = (
    label: string,
    current: string,
    destination: ReturnType<typeof findDestination>,
  ) => {
    const { notes, deleted, order } = destination;
    pending = label;
    title.textContent = label;
    choices.replaceChildren();
    create.hidden = true;
    trash.hidden = true;
    if (!notes.length) {
      description.textContent = missingLink(
        options.canCreate,
        deleted,
        Array.from(label).length > 80,
      );
    } else if (notes.length === 1 && notes[0].id === current) {
      description.textContent = local(
        "This link points to the open note.",
        "このリンクは今開いているノートを指しています。",
      );
    } else {
      description.textContent = local(
        "Several notes match. Choose by their order in the sidebar.",
        "同じタイトルのノートが複数あります。番号は一覧での順番です。",
      );
      if (notes.length === 1) {
        description.textContent = local(
          "You can now open this note.",
          "リンク先のノートを開けるようになりました。",
        );
      }
      for (const note of notes) {
        const choice = choiceButton(note, order.indexOf(note) + 1, note.id === current);
        choice.addEventListener("click", () => {
          const found = findDestination(label, options.notebook).notes.find(
            (item) => item.id === note.id,
          );
          if (found) {
            void visit(found);
            return;
          }
          describe(label, current, findDestination(label, options.notebook));
        });
        choices.append(choice);
      }
    }
    if (!panel.open) {
      panel.showModal();
    }
  };
  back.addEventListener("click", () => {
    const previous = options.notebook
      .list()
      .notes.find((note) => note.id === trail.at(-1));
    if (previous) {
      void visit(previous, undefined, true);
    }
  });
  bindLinks(follow);
  panel.addEventListener("close", () => {
    if (!document.querySelector("dialog[open]")) {
      options.resume();
    }
  });
  create.addEventListener("click", () => follow(pending, true));
  trash.addEventListener("click", () => {
    panel.close();
    buttonById("trash-open").click();
  });
  return refresh;
}
