import {
  type DocumentSelection,
  EditCommand,
  attachEditor,
  loadMarkdown,
  mountEditor,
  versionNodes,
} from "../../../browser/src/index.js";
import { renderEditableDocument } from "../../../browser/src/rich-text.js";
import { renderExtensions, renderInline } from "../extensions.js";
import { suggestionText } from "../completion.js";
import {
  type Criterion,
  type Generator,
  type Processor,
  continuationFor,
} from "../token-completion.js";
import { renderTable } from "../table.js";
import { deleteDraft, openDraft } from "../draft.js";
import { blockChanges, highlightText } from "../changes.js";

type Markdown = Awaited<ReturnType<typeof loadMarkdown>>;
type State = ReturnType<Markdown["current"]>;

function equal(actual: unknown, expected: unknown) {
  if (JSON.stringify(actual) !== JSON.stringify(expected)) {
    throw new Error(
      `Expected ${JSON.stringify(expected)}, received ${JSON.stringify(actual)}`,
    );
  }
}

function input(
  editor: HTMLElement,
  inputType: string,
  data: string | null = null,
  targetRanges: StaticRange[] = [],
) {
  editor.dispatchEvent(
    new InputEvent("beforeinput", { cancelable: true, inputType, data, targetRanges }),
  );
}

function clipboard(editor: HTMLElement, type: string, value = "") {
  const transfer = new DataTransfer();
  transfer.setData("text/plain", value);
  const event = new ClipboardEvent(type, { cancelable: true });
  // Firefox supplies a separate clipboard store for constructed events.
  Object.defineProperty(event, "clipboardData", { value: transfer });
  editor.dispatchEvent(event);
  return transfer.getData("text/plain");
}

function compose(editor: HTMLElement, value: string) {
  editor.dispatchEvent(new CompositionEvent("compositionstart"));
  editor.dispatchEvent(
    new InputEvent("input", {
      isComposing: true,
      inputType: "insertCompositionText",
      data: "e",
    }),
  );
  editor.dispatchEvent(new CompositionEvent("compositionend", { data: value }));
  input(editor, "insertFromComposition", value);
}

function insert(markdown: Markdown, text: string) {
  markdown.edit(EditCommand.ReplaceRange, markdown.current().selection, text);
}

async function fixture(seed: (markdown: Markdown) => void) {
  const [host, direct] = await Promise.all([
    loadMarkdown("./stratalith.wasm"),
    loadMarkdown("./stratalith.wasm"),
  ]);
  seed(host);
  seed(direct);
  const editor = document.createElement("div");
  document.body.replaceChildren(editor);
  attachEditor(editor, host, reportError);
  return { host, direct, editor };
}

function nodeAt(editor: HTMLElement, selector: string) {
  const text = editor.querySelector(selector)?.firstChild;
  if (!(text instanceof Text)) {
    throw new Error(`Missing text in ${selector}`);
  }
  return text;
}

function checkHistory(
  editor: HTMLElement,
  host: Markdown,
  direct: Markdown,
  before: DocumentSelection,
) {
  const edited = direct.current();
  equal(host.current(), edited);

  input(editor, "historyUndo");
  direct.edit(EditCommand.Undo, edited.selection);

  equal(host.current(), direct.current());
  equal(host.current().selection, before);

  input(editor, "historyRedo");
  direct.edit(EditCommand.Redo, before);

  equal(host.current(), edited);
  equal(direct.current(), edited);
}

async function replacement(dispatch: (editor: HTMLElement) => void) {
  const { host, direct, editor } = await fixture((markdown) =>
    insert(markdown, "a😀bc"),
  );
  const text = nodeAt(editor, "p");
  document.getSelection()?.setBaseAndExtent(text, 4, text, 1);
  const before: DocumentSelection = [0, 3, 0, 1, 0];

  dispatch(editor);
  direct.edit(EditCommand.ReplaceRange, before, "€");

  equal(editor.textContent, "a€c");
  checkHistory(editor, host, direct, before);
}

async function deletion(type: string) {
  const { host, direct, editor } = await fixture((markdown) =>
    insert(markdown, "one two"),
  );
  const text = nodeAt(editor, "p");
  const before = direct.current().selection;
  const target: DocumentSelection = [0, 4, 0, 7, 2];
  const range = new StaticRange({
    startContainer: text,
    startOffset: 4,
    endContainer: text,
    endOffset: 7,
  });

  input(editor, type, null, [range]);
  direct.edit(EditCommand.ReplaceRange, before, "", undefined, target);

  equal(editor.textContent, "one ");
  checkHistory(editor, host, direct, before);
}

async function backspace() {
  const { host, direct, editor } = await fixture((markdown) => {
    insert(markdown, "-");
    insert(markdown, " ");
    insert(markdown, "item");
  });
  document.getSelection()?.collapse(nodeAt(editor, "li p"), 0);
  const before: DocumentSelection = [2, 0, 2, 0, 0];

  input(editor, "deleteContentBackward");
  direct.edit(EditCommand.Backspace, before);

  equal(editor.innerHTML, "<p>item</p>");
  checkHistory(editor, host, direct, before);
}

async function enterBindings(inputType: string, command: EditCommand) {
  const { host, direct, editor } = await fixture((markdown) =>
    insert(markdown, "line"),
  );
  const text = nodeAt(editor, "p");
  document.getSelection()?.collapse(text, text.length);
  const before = direct.current().selection;

  input(editor, inputType);
  direct.edit(command, before);

  checkHistory(editor, host, direct, before);
}

async function tabBindings() {
  const { editor } = await fixture((markdown) =>
    markdown.edit(
      EditCommand.Paste,
      markdown.current().selection,
      "- before\n- target",
    ),
  );
  const first = nodeAt(editor, "li:first-child p");
  const second = nodeAt(editor, "li:nth-child(2) p");
  const tab = (shiftKey = false) => {
    const event = new KeyboardEvent("keydown", {
      key: "Tab",
      shiftKey,
      cancelable: true,
    });
    editor.dispatchEvent(event);
    return event.defaultPrevented;
  };
  document.getSelection()?.collapse(first, 0);

  const consumedAtFirstItem = tab();

  equal(consumedAtFirstItem, false);
  document.getSelection()?.collapse(second, 2);

  const consumedOnIndent = tab();

  equal(consumedOnIndent, true);
  equal(editor.querySelector("li li p")?.textContent, "target");
  equal(document.getSelection()?.anchorOffset, 2);

  const consumedOnOutdent = tab(true);

  equal(consumedOnOutdent, true);
  equal(editor.querySelector("li:nth-child(2) p")?.textContent, "target");
  equal(editor.querySelector("li li"), null);
}

async function incrementalRender() {
  await typingPreservesOtherParagraphs();
  await paragraphChangesPreserveLaterListItems();
  await compositionRepairsOnlyMutatedParagraphs();
}

async function typingPreservesOtherParagraphs() {
  const { editor } = await fixture((markdown) => {
    insert(markdown, "keep");
    markdown.edit(EditCommand.Enter, markdown.current().selection);
    insert(markdown, "edit");
  });
  const first = editor.firstElementChild;
  const unchanged = nodeAt(editor, "p");
  const edited = nodeAt(editor, "p:last-child");
  document.getSelection()?.setBaseAndExtent(edited, 4, edited, 4);
  input(editor, "insertText", "字");
  equal(editor.textContent, "keepedit字");
  equal(editor.firstElementChild === first && first?.firstChild === unchanged, true);

  // When the browser applies a mutation itself, restore all affected DOM from the engine.
  unchanged.data = "outside the engine";
  editor.dispatchEvent(new InputEvent("input", { inputType: "insertText", data: "!" }));
  equal(editor.textContent, "keepedit字!");
}

async function paragraphChangesPreserveLaterListItems() {
  const { host, editor } = await fixture((markdown) => {
    markdown.edit(
      EditCommand.Paste,
      markdown.current().selection,
      "AB\n\n- Item\n  - Child",
    );
  });
  const child = nodeAt(editor, "li li p");
  document.getSelection()?.collapse(nodeAt(editor, "p"), 1);

  input(editor, "insertParagraph");

  equal(editor.children.length, 3);
  equal(nodeAt(editor, "li li p") === child, true);
  document.getSelection()?.collapse(child, 2);
  input(editor, "insertText", "字");
  equal(host.toMarkdown().includes("Ch字ild"), true);
  input(editor, "historyUndo");
  const restored = nodeAt(editor, "li li p");
  input(editor, "historyUndo");
  equal(editor.children.length, 2);
  equal(nodeAt(editor, "li li p") === restored, true);
  document.getSelection()?.collapse(restored, 5);
  input(editor, "insertText", "語");
  equal(host.toMarkdown().includes("Child語"), true);
}

async function compositionRepairsOnlyMutatedParagraphs() {
  const { host, editor } = await fixture((markdown) => {
    markdown.edit(EditCommand.Paste, markdown.current().selection, "A\n\nB\n\nC");
  });
  const first = nodeAt(editor, "p");
  const middle = nodeAt(editor, "p:nth-child(2)");
  const last = nodeAt(editor, "p:last-child");
  document.getSelection()?.collapse(first, 1);
  editor.dispatchEvent(new CompositionEvent("compositionstart"));
  first.data = "Aかんじ";
  middle.data = "unrelated native mutation";
  await Promise.resolve();

  editor.dispatchEvent(new CompositionEvent("compositionend", { data: "漢字" }));

  equal(editor.textContent, "A漢字BC");
  equal(host.toMarkdown(), "A漢字\n\nB\n\nC\n");
  equal(nodeAt(editor, "p:last-child") === last, true);
  editor.dispatchEvent(new CompositionEvent("compositionstart"));
  last.data = "canceled";
  editor.dispatchEvent(new CompositionEvent("compositionend"));
  equal(editor.textContent, "A漢字BC");
  editor.dispatchEvent(new CompositionEvent("compositionstart"));
  editor.prepend("native");
  editor.dispatchEvent(new CompositionEvent("compositionend"));
  equal(editor.textContent, "A漢字BC");
}

async function cancellation() {
  const { host, direct, editor } = await fixture((markdown) => {
    insert(markdown, "a");
    insert(markdown, "b");
    markdown.edit(EditCommand.Undo, markdown.current().selection);
  });
  const before = direct.current();

  compose(editor, "");

  equal(host.current(), before);

  input(editor, "historyRedo");
  direct.edit(EditCommand.Redo, before.selection);

  equal(host.current(), direct.current());
  equal(editor.textContent, "ab");
}

async function copy(
  seed: (markdown: Markdown) => void,
  select: (editor: HTMLElement) => void,
  range: DocumentSelection,
  expected: string,
) {
  const { direct, editor } = await fixture(seed);
  select(editor);

  const copied = clipboard(editor, "copy");

  equal(copied, direct.selected(range));
  equal(copied, expected);
}

function coordinates(
  selection: DocumentSelection,
  focusParent: string,
  focusOffset: number,
) {
  const editor = document.createElement("div");
  editor.contentEditable = "true";
  document.body.replaceChildren(editor);
  const nodes: State["nodes"] = [
    {
      kind: "paragraph",
      children: [
        { kind: "text", value: "😀", children: [] },
        { kind: "strong", children: [{ kind: "text", value: "x", children: [] }] },
      ],
    },
    { kind: "paragraph", children: [] },
  ];

  const read = renderEditableDocument(editor, nodes, selection);

  const native = document.getSelection();
  equal(native?.focusNode?.parentElement?.tagName, focusParent);
  equal(native?.focusOffset, focusOffset);
  equal(read(native), selection);
}

async function nonCancelableReplacement() {
  const { host, direct, editor } = await fixture((markdown) =>
    insert(markdown, "old word"),
  );
  const before = direct.current().selection;
  const text = nodeAt(editor, "p");
  const range = new StaticRange({
    startContainer: text,
    startOffset: 0,
    endContainer: text,
    endOffset: 3,
  });
  const init = {
    inputType: "insertReplacementText",
    data: "new",
    targetRanges: [range],
  };

  editor.dispatchEvent(new InputEvent("beforeinput", init));
  editor.replaceChildren("tentative native DOM");
  editor.dispatchEvent(new InputEvent("input", init));
  direct.edit(EditCommand.ReplaceRange, before, "new", undefined, [0, 0, 0, 3, 0]);

  equal(editor.textContent, "new word");
  checkHistory(editor, host, direct, before);
}

async function structuredPaste(dispatch: (editor: HTMLElement, text: string) => void) {
  const { host, editor } = await fixture((markdown) => insert(markdown, "L😀R"));
  const text = nodeAt(editor, "p");
  document.getSelection()?.setBaseAndExtent(text, 3, text, 1);

  dispatch(editor, "## Heading\n\n- **Item**");

  equal(
    Array.from(editor.children, (element) => element.tagName),
    ["P", "H2", "UL", "P"],
  );
  equal(editor.querySelector("h2")?.textContent, "Heading");
  equal(editor.querySelector("li strong")?.textContent, "Item");
  equal(editor.firstElementChild?.textContent, "L");
  equal(editor.lastElementChild?.textContent, "R");
  const pasted = host.current();

  input(editor, "historyUndo");

  equal(editor.textContent, "L😀R");
  equal(host.current().selection, [0, 2, 0, 1, 0]);

  input(editor, "historyRedo");

  equal(host.current(), pasted);
}

async function restoredCursorMotion(command: EditCommand, from: number, to: number) {
  const editor = await loadMarkdown("./stratalith-commonmark.wasm");
  const source = await loadMarkdown("./stratalith.wasm", (snapshot) => {
    editor.restoreDraft(snapshot());
  });
  insert(source, "👍🏽e\u0301  don't!");

  const result = editor.edit(command, [0, from, 0, from, 0]);

  equal(result?.selection.slice(0, 4), [0, to, 0, to]);
}

async function restoredCursorMotions() {
  await restoredCursorMotion(EditCommand.Right, 0, 2);
  await restoredCursorMotion(EditCommand.Left, 4, 2);
  await restoredCursorMotion(EditCommand.WordRight, 4, 11);
  await restoredCursorMotion(EditCommand.WordLeft, 11, 6);
}

async function emojiDeletion(
  type: string,
  caret: number,
  ranges: (range: StaticRange) => StaticRange[] = (range) => [range],
) {
  const { host, editor } = await fixture((markdown) => insert(markdown, "a👍🏽b"));
  const text = nodeAt(editor, "p");
  document.getSelection()?.collapse(text, caret);
  const range = new StaticRange({
    startContainer: text,
    startOffset: 1,
    endContainer: text,
    endOffset: 5,
  });

  input(editor, type, null, ranges(range));

  equal(editor.textContent, "ab");

  input(editor, "historyUndo");

  equal(editor.textContent, "a👍🏽b");
  equal(host.current().selection[1], Array.from(text.data.slice(0, caret)).length);
}

async function formattedCut() {
  const { editor } = await fixture((markdown) =>
    markdown.edit(EditCommand.Paste, markdown.current().selection, "a **bold** b"),
  );
  const bold = nodeAt(editor, "strong");
  document.getSelection()?.setBaseAndExtent(bold, 4, bold, 0);

  const cut = clipboard(editor, "cut");

  equal(cut, "**bold**");
  equal(editor.textContent, "a  b");

  input(editor, "historyUndo");

  equal(editor.querySelector("strong")?.textContent, "bold");
  equal(document.getSelection()?.toString(), "bold");
  equal(document.getSelection()?.anchorOffset, 4);

  input(editor, "historyRedo");
  clipboard(editor, "paste", cut);

  equal(editor.querySelector("strong")?.textContent, "bold");
}

async function orderedListClipboard() {
  const { editor } = await fixture((markdown) =>
    markdown.edit(
      EditCommand.Paste,
      markdown.current().selection,
      "1. First\n2. Second\n3. Third",
    ),
  );
  const first = nodeAt(editor, "li:first-child p");
  const last = nodeAt(editor, "li:last-child p");
  document.getSelection()?.setBaseAndExtent(last, last.length, first, 0);

  const copied = clipboard(editor, "copy");
  const cut = clipboard(editor, "cut");

  equal(copied, "1. First\n2. Second\n3. Third");
  equal(cut, "1. First\n2. Second\n3. Third");
  clipboard(editor, "paste", cut);
  const items = () =>
    Array.from(editor.querySelectorAll("ol > li"), (item) => item.textContent);
  const expected = ["First", "Second", "Third"];
  equal(items(), expected);

  input(editor, "historyUndo");
  equal(items(), [""]);

  input(editor, "historyRedo");
  equal(items(), expected);
}

async function codeClipboard() {
  const { direct, editor } = await fixture((markdown) =>
    markdown.edit(EditCommand.Paste, markdown.current().selection, "```rs\na😀z\n```"),
  );
  const text = nodeAt(editor, "pre");
  document.getSelection()?.setBaseAndExtent(text, 3, text, 1);

  const cut = clipboard(editor, "cut");

  equal(cut, "😀");
  equal(direct.selected([0, 1, 0, 2, 0]), "```rs\n😀\n```");
  clipboard(editor, "paste", cut);
  equal(editor.querySelector("pre")?.textContent, "a😀z\n");
}

async function editAcrossCodeAndParagraph() {
  const { host, direct, editor } = await fixture((markdown) =>
    markdown.edit(
      EditCommand.Paste,
      markdown.current().selection,
      "Before\n\n```rs\na😀z\n```",
    ),
  );
  const paragraph = nodeAt(editor, "p");
  const code = nodeAt(editor, "pre");
  document.getSelection()?.setBaseAndExtent(code, 3, paragraph, 2);
  const before: DocumentSelection = [1, 2, 0, 2, 0];

  input(editor, "insertText", "猫");
  direct.edit(EditCommand.ReplaceRange, before, "猫");

  equal(editor.querySelector("p")?.textContent, "Be猫");
  equal(editor.querySelector("pre")?.textContent, "z\n");
  equal(editor.querySelector("pre")?.dataset.language, "rs");
  checkHistory(editor, host, direct, before);
}

async function destroyDetachesInput() {
  const element = document.createElement("div");
  element.contentEditable = "false";
  document.body.replaceChildren(element);
  const editor = await mountEditor(element, { wasmUrl: "./stratalith.wasm" });

  editor.destroy();
  input(element, "insertText", "x");

  equal(element.contentEditable, "false");
  equal(element.textContent, "");
}

async function duplicateAttachmentIsRejected() {
  const element = document.createElement("div");
  const markdown = await loadMarkdown("./stratalith.wasm");
  const pending = mountEditor(element, { wasmUrl: "./stratalith.wasm" });

  let failure;
  try {
    attachEditor(element, markdown, reportError);
  } catch (error) {
    failure = String(error);
  }
  const mounted = await pending;

  equal(failure, "Error: An editor is already mounted on this element");
  mounted.destroy();
  const next = attachEditor(element, markdown, reportError);
  next.destroy();
}

async function remountAcceptsInput() {
  const element = document.createElement("div");
  document.body.replaceChildren(element);
  const options = { wasmUrl: "./stratalith.wasm" };
  const first = await mountEditor(element, options);
  first.destroy();

  const second = await mountEditor(element, options);
  first.destroy();
  input(element, "insertText", "x");

  equal(element.textContent, "x");
  second.destroy();
}

async function headingShortcutHistory() {
  const { editor } = await fixture((markdown) => insert(markdown, "#"));

  input(editor, "insertText", " ");
  const heading = editor.innerHTML;
  input(editor, "historyUndo");
  const literal = editor.innerHTML;
  input(editor, "historyUndo");
  const beforeSpace = editor.innerHTML;
  input(editor, "historyRedo");
  const restoredLiteral = editor.innerHTML;
  input(editor, "historyRedo");

  equal(heading, "<h1><br></h1>");
  equal(literal, "<p># </p>");
  equal(beforeSpace, "<p>#</p>");
  equal(restoredLiteral, literal);
  equal(editor.innerHTML, heading);
}

async function sharedHeading() {
  const source = await loadMarkdown("./stratalith.wasm");
  const element = document.createElement("div");
  document.body.replaceChildren(element);
  const peer = await mountEditor(element, { wasmUrl: "./stratalith.wasm" });
  const receiver = peer.sharing;
  const pasted = source.edit(EditCommand.Paste, source.current().selection, "# **猫**");
  if (!pasted?.operations) {
    throw new Error("Expected a committed paste");
  }

  for (const operation of pasted.operations()) {
    await receiver.applyRemote(operation);
    await receiver.applyRemote(operation);
  }

  equal(element.querySelector("h1 strong")?.textContent, "猫");
  peer.destroy();
}

async function sharedTable() {
  const [source, receiver] = await Promise.all([
    loadMarkdown("./stratalith.wasm"),
    loadMarkdown("./stratalith.wasm"),
  ]);
  const editor = document.createElement("div");
  document.body.replaceChildren(editor);
  const mounted = attachEditor(editor, receiver, reportError, {
    renderExtension: renderTable,
  });
  const peer = mounted.sharing;
  const markdown = "| A | B |\n| --- | ---: |\n| **one** | two |\n";

  const pasted = source.edit(EditCommand.Paste, source.current().selection, markdown);
  if (!pasted?.operations) {
    throw new Error("Expected table paste operations");
  }
  for (const operation of pasted.operations()) {
    await peer.applyRemote(operation);
  }
  const cell = nodeAt(editor, "td:last-child p");
  document.getSelection()?.setBaseAndExtent(cell, 0, cell, cell.length);
  const copied = clipboard(editor, "copy");
  input(editor, "insertText", "three");

  equal(editor.querySelector("table td strong")?.textContent, "one");
  equal(editor.querySelector("table td:last-child")?.textContent, "three");
  equal(copied, "two");
  equal(receiver.toMarkdown(), markdown.replace("two", "three"));
  mounted.destroy();
}

async function typedTable() {
  const markdown = await loadMarkdown("./stratalith.wasm");
  const editor = document.createElement("div");
  document.body.replaceChildren(editor);
  const mounted = attachEditor(editor, markdown, reportError, {
    renderExtension: renderTable,
  });
  for (const line of ["|a|b|", "|-|-|"]) {
    for (const character of line) {
      input(editor, "insertText", character);
    }
    input(editor, "insertParagraph");
  }

  const headers = Array.from(
    editor.querySelectorAll("table th"),
    (cell) => cell.textContent,
  );
  const output = markdown.toMarkdown();
  input(editor, "historyUndo");

  equal(headers, ["a", "b"]);
  equal(output, "| a | b |\n| --- | --- |\n");
  equal(
    Array.from(editor.querySelectorAll("p"), (node) => node.textContent),
    ["|a|b|", "|-|-|"],
  );
  mounted.destroy();
}

async function tabThroughTable() {
  let changes = 0;
  const markdown = await loadMarkdown("./stratalith.wasm", () => {
    changes++;
  });
  const editor = document.createElement("div");
  document.body.replaceChildren(editor);
  const mounted = attachEditor(editor, markdown, reportError, {
    renderExtension: renderTable,
  });
  const header = "| a | b |\n| --- | ---: |\n";
  clipboard(editor, "paste", header);
  document.getSelection()?.collapse(nodeAt(editor, "th p"), 0);
  const tab = () => {
    const event = new KeyboardEvent("keydown", { key: "Tab", cancelable: true });
    editor.dispatchEvent(event);
    return event.defaultPrevented;
  };
  const focusedCell = () => {
    const node = document.getSelection()?.focusNode;
    if (!node || !editor.contains(node)) {
      return null;
    }
    return node.parentElement?.closest("th, td");
  };

  const moved = tab();
  const secondCell = focusedCell();
  const beforeAppend = markdown.toMarkdown();
  const changesAfterMove = changes;
  const appended = tab();
  const firstBodyCell = editor.querySelector("tbody td");

  equal(moved, true);
  equal(secondCell?.textContent, "b");
  equal(beforeAppend, header);
  equal(changesAfterMove, 1);
  equal(appended, true);
  equal(focusedCell() === firstBodyCell, true);
  equal(editor.querySelectorAll("tbody td").length, 2);
  equal(markdown.toMarkdown(), header + "|  |  |\n");

  input(editor, "historyUndo");

  equal(markdown.toMarkdown(), header);
  equal(focusedCell()?.textContent, "b");

  input(editor, "historyRedo");

  equal(markdown.toMarkdown(), header + "|  |  |\n");
  equal(focusedCell() === editor.querySelector("tbody td"), true);
  mounted.destroy();
}

async function enterAfterTable() {
  const header = "| a | b |\n| --- | --- |\n";
  for (const row of ["| first | last |\n", "| first |  |\n", ""]) {
    const markdown = await loadMarkdown("./stratalith.wasm");
    const editor = document.createElement("div");
    document.body.replaceChildren(editor);
    const mounted = attachEditor(editor, markdown, reportError, {
      renderExtension: renderTable,
    });
    clipboard(editor, "paste", header + row);
    const cells = editor.querySelectorAll("table p");
    document.getSelection()?.selectAllChildren(cells[cells.length - 1]);
    document.getSelection()?.collapseToEnd();

    input(editor, "insertParagraph");
    input(editor, "insertText", "After");

    equal(editor.querySelector("table + p")?.textContent, "After");
    equal(markdown.toMarkdown(), header + row + "\nAfter\n");
    mounted.destroy();
  }
}

async function tableCellEditsPreserveGfm() {
  const header = "| a | b |\n| --- | --- |\n";
  const seed = "| first |  |\n";
  for (const [edit, expected] of [
    [
      (editor: HTMLElement) => {
        document.getSelection()?.collapse(nodeAt(editor, "td:first-child p"), 5);
        input(editor, "insertParagraph");
      },
      seed,
    ],
    [(editor: HTMLElement) => input(editor, "insertLineBreak"), seed],
    [
      (editor: HTMLElement) => {
        input(editor, "insertText", "-");
        input(editor, "insertText", " ");
      },
      "| first | \\-&#32; |\n",
    ],
    [(editor: HTMLElement) => clipboard(editor, "paste", "- list"), seed],
    [(editor: HTMLElement) => input(editor, "deleteContentBackward"), seed],
  ] as const) {
    const markdown = await loadMarkdown("./stratalith.wasm");
    const editor = document.createElement("div");
    document.body.replaceChildren(editor);
    const mounted = attachEditor(editor, markdown, reportError, {
      renderExtension: renderTable,
    });
    clipboard(editor, "paste", header + seed);
    document.getSelection()?.collapse(editor.querySelector("td:last-child p"), 0);

    edit(editor);

    equal(editor.querySelectorAll("tbody td").length, 2);
    equal(markdown.toMarkdown(), header + expected);
    mounted.destroy();
  }
}

async function clearDocumentContainingATable() {
  for (const legacy of [false, true]) {
    let snapshot = new Uint8Array();
    const capture = (read: () => Uint8Array) => {
      snapshot = new Uint8Array(read());
    };
    const markdown = await loadMarkdown("./stratalith.wasm", capture);
    const editor = document.createElement("div");
    document.body.replaceChildren(editor);
    const table = "| a | b |\n| --- | --- |";
    markdown.edit(EditCommand.Paste, markdown.current().selection, table);
    if (legacy) {
      const stock = await loadMarkdown("./stratalith-commonmark.wasm", capture);
      stock.restoreDraft(snapshot);
      stock.edit(EditCommand.Backspace, [2, 0, 3, 1, 0]);
      markdown.restoreDraft(snapshot);
    }
    const mounted = attachEditor(editor, markdown, reportError, {
      renderExtension: renderTable,
    });
    const before = editor.innerHTML;
    document.getSelection()?.selectAllChildren(editor);

    input(editor, "deleteContentBackward");

    equal(editor.innerHTML, "<p><br></p>");
    equal(markdown.toMarkdown(), "");

    input(editor, "historyUndo");

    equal(editor.innerHTML, before);
    mounted.destroy();
  }
}

async function extensionsAreSelectedByTheWasmApplication() {
  const [stock, demo] = await Promise.all([
    loadMarkdown("./stratalith-commonmark.wasm"),
    loadMarkdown("./stratalith.wasm"),
  ]);
  const source = "| a |\n| - |";

  stock.edit(EditCommand.Paste, stock.current().selection, source);
  demo.edit(EditCommand.Paste, demo.current().selection, source);

  equal(stock.current().nodes[0]?.kind, "paragraph");
  equal(stock.theme, undefined);
  equal(demo.current().nodes[0]?.kind, "extensionBlock");
}

async function remoteSplitPreservesCaret() {
  const source = await loadMarkdown("./stratalith.wasm");
  const element = document.createElement("div");
  document.body.replaceChildren(element);
  const peer = await mountEditor(element, { wasmUrl: "./stratalith.wasm" });
  const origin = source.sharing;
  const receiver = peer.sharing;
  const batches: (readonly Uint8Array[])[] = [];
  receiver.onLocalOperations((batch) => batches.push(batch));
  insert(source, "abcd");
  const seed = origin.operation(0);
  if (!seed) {
    throw new Error("Missing initial insertion");
  }
  await receiver.applyRemote(seed);
  document.getSelection()?.collapse(nodeAt(element, "p"), 3);

  source.edit(EditCommand.Enter, [0, 2, 0, 2, 0]);
  const split = origin.operation(1);
  if (!split) {
    throw new Error("Missing paragraph split");
  }
  await receiver.applyRemote(split);
  input(element, "insertText", "X");

  const paragraphs = Array.from(
    element.querySelectorAll("p"),
    (paragraph) => paragraph.textContent,
  );
  equal(paragraphs, ["ab", "cXd"]);
  equal(
    batches.map((batch) => batch.length),
    [1],
  );
  for (const operation of batches[0]) {
    origin.applyRemote(operation);
  }
  equal(
    source.current().nodes.map((node) => node.children[0]),
    [
      { kind: "text", value: "ab", children: [] },
      { kind: "text", value: "cXd", children: [] },
    ],
  );
  peer.destroy();
}

async function sharedShortcutPublishesEveryLocalOperation() {
  const element = document.createElement("div");
  document.body.replaceChildren(element);
  const editor = await mountEditor(element, { wasmUrl: "./stratalith.wasm" });
  const batches: number[] = [];
  editor.sharing.onLocalOperations((batch) => batches.push(batch.length));

  input(element, "historyUndo");
  input(element, "insertText", "# ");
  input(element, "historyUndo");
  input(element, "historyRedo");

  equal(batches, [2, 1, 1]);
  equal(element.querySelector("h1")?.textContent, "");
  editor.destroy();
}

async function collapseAll(key: string, expected: number[]) {
  const { editor, host } = await fixture((markdown) => {
    markdown.edit(EditCommand.Paste, markdown.current().selection, "one\n\ntwo");
  });
  editor.dispatchEvent(
    new KeyboardEvent("keydown", { key: "a", ctrlKey: true, cancelable: true }),
  );

  editor.dispatchEvent(new KeyboardEvent("keydown", { key, cancelable: true }));

  equal(host.current().selection.slice(0, 4), expected);
}

async function deleteSelectedTable() {
  const markdown = await loadMarkdown("./stratalith.wasm");
  const editor = document.createElement("div");
  document.body.replaceChildren(editor);
  const mounted = attachEditor(editor, markdown, reportError, {
    renderExtension: renderTable,
  });
  const key = (name: string, shiftKey = false) =>
    editor.dispatchEvent(
      new KeyboardEvent("keydown", { key: name, shiftKey, cancelable: true }),
    );
  clipboard(editor, "paste", "# いいね\n\n|  |  |\n| --- | --- |\n|  |  |\n|  |  |");
  const cell = editor.querySelector("td p");
  if (!cell) {
    throw new Error("Missing empty table cell");
  }
  document.getSelection()?.collapse(cell, 0);

  key("Escape");
  const selected = editor.querySelector("table[data-block-selected]");
  const copied = clipboard(editor, "copy");
  key("Backspace");
  const remaining = markdown.toMarkdown();
  input(editor, "historyUndo");
  const restored = editor.querySelector("table[data-block-selected]");
  key("ArrowUp", true);
  const count = editor.querySelectorAll("[data-block-selected]").length;
  key("Escape");

  equal(Boolean(selected), true);
  equal(copied.startsWith("|  |  |"), true);
  equal(remaining, "# いいね\n");
  equal(Boolean(restored), true);
  equal(count, 2);
  equal(editor.querySelector("[data-block-selected]"), null);
  mounted.destroy();
}

async function moveTableUpFromCell() {
  const markdown = await loadMarkdown("./stratalith.wasm");
  const editor = document.createElement("div");
  document.body.replaceChildren(editor);
  const mounted = attachEditor(editor, markdown, reportError, {
    renderExtension: renderTable,
  });
  clipboard(editor, "paste", "# Title\n\n| A | B |\n| --- | --- |\n| C | D |");
  const cell = editor.querySelector("td:last-child p");
  if (!cell) {
    throw new Error("Missing table cell");
  }
  document.getSelection()?.collapse(cell, 0);

  editor.dispatchEvent(
    new KeyboardEvent("keydown", {
      key: "ArrowUp",
      altKey: true,
      shiftKey: true,
      cancelable: true,
    }),
  );

  equal(
    Array.from(editor.children, (child) => child.tagName),
    ["TABLE", "H1"],
  );
  mounted.destroy();
}

async function tableContracts() {
  await moveTableUpFromCell();
  await deleteSelectedTable();
  await sharedTable();
  await typedTable();
  await tabThroughTable();
  await enterAfterTable();
  await tableCellEditsPreserveGfm();
  await clearDocumentContainingATable();
  await extensionsAreSelectedByTheWasmApplication();
}

function childStyle(editor: HTMLElement, selector: string) {
  const child = editor.querySelector(selector);
  if (!child) {
    throw new Error(`Missing ${selector}`);
  }
  return getComputedStyle(child);
}

async function customThemeWithoutBundledStyles() {
  const element = document.createElement("div");
  document.body.replaceChildren(element);

  const editor = await mountEditor(element, {
    wasmUrl: "./stratalith-commonmark.wasm",
    theme: "font-size: 19px; & p { line-height: 30px; }",
  });

  equal(getComputedStyle(element).fontSize, "19px");
  equal(childStyle(element, "p").lineHeight, "30px");
  editor.destroy();
}

async function gfmListRendering() {
  const markdown = await loadMarkdown("./stratalith.wasm");
  const editor = document.createElement("div");
  document.body.replaceChildren(editor);
  const source = "- [X] ~~draft~~\n- [ ] www.example.org";

  markdown.edit(EditCommand.Paste, markdown.current().selection, source);
  const mounted = attachEditor(editor, markdown, reportError, { renderInline });

  equal(editor.querySelectorAll("li input:enabled:checked").length, 1);
  equal(editor.querySelectorAll("li input:enabled:not(:checked)").length, 1);
  equal(editor.querySelector("li del")?.textContent, "draft");
  equal(editor.querySelector("li a")?.getAttribute("href"), "http://www.example.org");
  mounted.destroy();
}

async function taskClipboard() {
  const markdown = await loadMarkdown("./stratalith.wasm");
  const editor = document.createElement("div");
  document.body.replaceChildren(editor);
  const source = "- [x] parent\n  - [ ] child";
  markdown.edit(EditCommand.Paste, markdown.current().selection, source);
  const mounted = attachEditor(editor, markdown, reportError, { renderInline });
  const [first, last] = editor.querySelectorAll("li > p");
  document.getSelection()?.setBaseAndExtent(first, 0, last, last.childNodes.length);

  const copied = clipboard(editor, "copy");
  const cut = clipboard(editor, "cut");
  clipboard(editor, "paste", copied);

  equal(copied, source);
  equal(cut, source);
  equal(markdown.toMarkdown(), source + "\n");
  mounted.destroy();
}

async function toggleTask() {
  const markdown = await loadMarkdown("./stratalith.wasm");
  const editor = document.createElement("div");
  document.body.replaceChildren(editor);
  const source = "- [X] first\n- [ ] **second**\n";
  markdown.edit(EditCommand.Paste, markdown.current().selection, source);
  const mounted = attachEditor(editor, markdown, reportError, { renderInline });
  const second = () => editor.querySelectorAll<HTMLInputElement>("li input")[1];

  second().click();
  const checked = second().checked;
  const saved = markdown.toMarkdown();
  input(editor, "historyUndo");
  const undone = markdown.toMarkdown();
  input(editor, "historyRedo");
  const redone = markdown.toMarkdown();
  second().click();

  equal(checked, true);
  equal(saved, "- [X] first\n- [x] **second**\n");
  equal(undone, source);
  equal(redone, saved);
  equal(second().checked, false);
  equal(markdown.toMarkdown(), source);
  mounted.destroy();
}

async function extensionStyles() {
  const markdown = await loadMarkdown("./stratalith.wasm");
  const editor = document.createElement("div");
  document.body.replaceChildren(editor);
  const source = [
    ":::note\n[[Help]] and $x$\n:::",
    ":::warning\nWatch out\n:::",
    "| Name |\n| --- |\n| Ada |",
    "```mermaid\nA --> B\n```",
  ].join("\n\n");
  markdown.edit(EditCommand.Paste, markdown.current().selection, source);

  const mounted = attachEditor(editor, markdown, reportError, {
    renderExtension: renderExtensions(markdown.preview),
    renderInline,
  });

  equal(childStyle(editor, "[data-callout=note]").borderLeftColor, "rgb(65, 131, 205)");
  equal(
    childStyle(editor, "[data-callout=warning]").borderLeftColor,
    "rgb(203, 134, 19)",
  );
  equal(childStyle(editor, "[data-extension-part=title]").fontWeight, "700");
  equal(
    childStyle(editor, "[data-extension-inline='example.wiki']").color,
    "rgb(56, 122, 202)",
  );
  equal(childStyle(editor, "var").fontStyle, "italic");
  equal(childStyle(editor, "th").paddingLeft, "12px");
  equal(childStyle(editor, "td").borderTopWidth, "1px");
  equal(childStyle(editor, "figcaption").fontSize, "19.55px");
  equal(childStyle(editor, "figcaption").textAlign, "center");
  mounted.destroy();
}

async function pasteContracts() {
  await structuredPaste((editor, text) => clipboard(editor, "paste", text));
  await structuredPaste((editor, text) => input(editor, "insertFromPaste", text));
  await longPaste("");
  await longPaste("height: 240px; overflow: auto");
}

async function longPaste(style: string) {
  const editor = document.createElement("div");
  editor.style.cssText = style;
  document.body.replaceChildren(editor);
  const mounted = await mountEditor(editor, { wasmUrl: "./stratalith.wasm" });
  editor.focus();
  const line = "日本語の折り返し".repeat(12);
  const item = `  - **見出し**\n    - ${line}\n      - ${line}\n      - ${line}\n`;
  const source = `- 章\n${item.repeat(4)}\n`.repeat(7) + "最後の行";

  clipboard(editor, "paste", source);

  const caret = document.getSelection()?.getRangeAt(0).getBoundingClientRect();
  const bounds = editor.getBoundingClientRect();

  equal(editor.textContent?.endsWith("最後の行"), true);
  equal(mounted.toMarkdown().trimEnd().endsWith("最後の行"), true);
  equal(document.getSelection()?.focusNode?.textContent, "最後の行");
  equal(caret && caret.top >= 0 && caret.bottom <= window.innerHeight + 1, true);
  equal(caret && caret.top >= bounds.top && caret.bottom <= bounds.bottom + 1, true);
  mounted.destroy();
}

async function sharedTheme() {
  const wasmUrl = "./stratalith.wasm";
  const plain = document.createElement("div");
  const themed = document.createElement("div");
  document.body.replaceChildren(plain, themed);
  const original = getComputedStyle(plain).fontSize;
  const first = await mountEditor(plain, { wasmUrl, theme: false });
  const second = await mountEditor(themed, { wasmUrl });

  const source = "# Title\n\n> Quote\n\n- **Bold**\n- *Italic*\n\n```\ncode\n```";

  clipboard(themed, "paste", source);

  equal(getComputedStyle(plain).fontSize, original);
  equal(getComputedStyle(themed).fontSize, "17px");
  equal(childStyle(themed, "h1").fontSize, "34px");
  equal(childStyle(themed, "h1").paddingBottom, "6px");
  equal(childStyle(themed, "blockquote").marginTop, "14px");
  equal(childStyle(themed, "blockquote").borderLeftWidth, "4px");
  equal(childStyle(themed, "strong").fontWeight, "700");
  equal(childStyle(themed, "em").fontStyle, "italic");
  equal(childStyle(themed, "li + li").marginTop, "0px");
  equal(childStyle(themed, "pre").borderRadius, "4px");
  equal(childStyle(themed, "pre").paddingLeft, "14px");
  equal(second.toMarkdown().trim(), source);

  second.destroy();

  equal(getComputedStyle(themed).fontSize, original);
  first.destroy();
}

async function exitFixture() {
  const source = ":::warning\n```\na\nb\n```\n:::";
  const { host, editor } = await fixture((md) =>
    md.edit(EditCommand.Paste, md.current().selection, source),
  );
  const press = (key: string, metaKey = false) =>
    editor.dispatchEvent(
      new KeyboardEvent("keydown", { key, metaKey, cancelable: true }),
    );
  return { host, editor, press };
}

async function previewParagraph() {
  const { host, editor, press } = await exitFixture();
  const before = host.current();

  press("ArrowDown");
  const inner = editor.querySelector("pre + [data-paragraph-exit]") !== null;
  press("ArrowDown");
  const outer = editor.querySelector(":scope > [data-paragraph-exit]") !== null;
  press("ArrowUp");
  const back = editor.querySelector("pre + [data-paragraph-exit]") !== null;
  press("ArrowUp");
  const after = host.current();

  equal([inner, outer, back], [true, true, true]);
  equal(after, before);
  equal(editor.querySelector("[data-paragraph-exit]"), null);
}

async function commitParagraph() {
  const { host, editor, press } = await exitFixture();
  const before = host.current();
  press("ArrowDown");
  press("ArrowDown");

  compose(editor, "本文");
  const after = host.current();
  input(editor, "historyUndo");
  const undone = host.current();

  equal(after.nodes[1], {
    kind: "paragraph",
    children: [{ kind: "text", value: "本文", children: [] }],
  });
  equal(undone.nodes, before.nodes);
}

async function explicitParagraph() {
  const { host, press } = await exitFixture();

  press("Enter", true);
  const warning = host.current().nodes[0];

  equal(
    warning.children.map((node) => node.kind),
    ["codeBlock", "paragraph"],
  );
}

async function downWithinCode() {
  const { editor, press } = await exitFixture();
  document.getSelection()?.collapse(nodeAt(editor, "pre"), 0);

  const native = press("ArrowDown");

  equal(native, true);
  equal(editor.querySelector("[data-paragraph-exit]"), null);
}

async function shareParagraph() {
  const element = document.createElement("div");
  document.body.replaceChildren(element);
  const editor = await mountEditor(element, {
    wasmUrl: "./stratalith.wasm",
    renderExtension: renderExtensions((_id, source) => source),
  });
  const batches: number[] = [];
  editor.sharing.onLocalOperations((batch) => batches.push(batch.length));
  clipboard(element, "paste", ":::warning\n```\ncode\n```\n:::");
  const initial = batches.length;

  element.dispatchEvent(
    new KeyboardEvent("keydown", { key: "ArrowDown", cancelable: true }),
  );
  const during = batches.length;
  input(element, "insertText", "中");
  const source = editor.toMarkdown();

  equal(during, initial);
  equal(batches.length, initial + 1);
  equal(source, ":::warning\n```\ncode\n```\n\n中\n:::\n");
  editor.destroy();
}

async function leaveTable() {
  const editor = document.createElement("div");
  document.body.replaceChildren(editor);
  const md = await loadMarkdown("./stratalith.wasm");
  md.edit(
    EditCommand.Paste,
    md.current().selection,
    "| a | b |\n| --- | --- |\n| c | d |",
  );
  const mounted = attachEditor(editor, md, reportError, {
    renderExtension: renderTable,
  });
  const down = () =>
    editor.dispatchEvent(
      new KeyboardEvent("keydown", { key: "ArrowDown", cancelable: true }),
    );
  document.getSelection()?.collapse(nodeAt(editor, "th p"), 0);

  const inHeader = down();
  document.getSelection()?.collapse(nodeAt(editor, "td p"), 0);
  const lastRow = down();
  input(editor, "insertText", "after");

  equal(inHeader, true);
  equal(lastRow, false);
  equal(
    md.current().nodes.map((node) => node.kind),
    ["extensionBlock", "paragraph"],
  );
  equal(editor.querySelector("table + p")?.textContent, "after");
  mounted.destroy();
}

async function dismissParagraphPreview(key: string) {
  const { host, editor, press } = await exitFixture();
  const before = host.current();
  press("ArrowDown");

  press(key);
  const after = host.current();

  equal(editor.querySelector("[data-paragraph-exit]"), null);
  equal(after, before);
}

async function deleteParagraphPreview(inputType: string) {
  const { host, editor, press } = await exitFixture();
  const before = host.current();
  press("ArrowDown");

  input(editor, inputType);
  const after = host.current();

  equal(after, before);
  equal(editor.querySelector("[data-paragraph-exit]"), null);
}

async function deleteEmptyExit(inputType: string) {
  const { host, editor, press } = await exitFixture();
  const before = host.current();
  press("Enter", true);
  const inserted = host.current();

  input(editor, inputType);
  const after = host.current();
  input(editor, "historyUndo");
  const undone = host.current();

  equal(after.nodes, before.nodes);
  equal(after.selection.slice(0, 4), before.selection.slice(0, 4));
  equal(undone.nodes, inserted.nodes);
}

async function keyboardContracts() {
  await deleteParagraphPreview("deleteContentBackward");
  await deleteParagraphPreview("deleteContentForward");
  await dismissParagraphPreview("Delete");
  await dismissParagraphPreview("Backspace");
  await deleteEmptyExit("deleteContentBackward");
  await deleteEmptyExit("deleteContentForward");
  await shareParagraph();
  await leaveTable();
  await previewParagraph();
  await commitParagraph();
  await explicitParagraph();
  await downWithinCode();
  await collapseAll("ArrowLeft", [0, 0, 0, 0]);
  await collapseAll("ArrowRight", [1, 3, 1, 3]);
  await enterBindings("insertParagraph", EditCommand.Enter);
  await enterBindings("insertLineBreak", EditCommand.HardBreak);
  await tabBindings();
}

async function localDraftKeepsOperationsWhenShared() {
  const id = crypto.randomUUID();
  const stored = await openDraft(id);
  let saving: Promise<void> | undefined;
  const local = await loadMarkdown("./stratalith.wasm", (capture) => {
    saving = stored.save(capture, local.mergeDraft);
  });
  insert(local, "first");
  await saving;
  insert(local, " second");
  await saving;
  const shared = await loadMarkdown("./stratalith.wasm");
  const peer = shared.sharing;

  const reopened = await openDraft(id);
  shared.restoreDraft(reopened.snapshot ?? new Uint8Array());
  const second = peer.operation(1);

  equal(shared.toMarkdown().trim(), "first second");
  equal(second !== null, true);
  equal(peer.operation(2), null);
}

async function concurrentDraftSavesKeepBothOfflineBranches() {
  const id = crypto.randomUUID();
  const open = async () => {
    let saving: Promise<void> | undefined;
    const editor = await loadMarkdown("./stratalith.wasm", (capture) => {
      saving = draft.save(capture, editor.mergeDraft);
    });
    const draft = await openDraft(id);
    return async (text: string) => {
      insert(editor, text);
      await saving;
    };
  };
  const [left, right] = await Promise.all([open(), open()]);
  const restored = await loadMarkdown("./stratalith.wasm");

  await left("A");
  await right("B");
  await right("C");
  const saved = await openDraft(id);
  const savedBytes = saved.snapshot ?? new Uint8Array();
  restored.restoreDraft(savedBytes);

  const text = restored.toMarkdown().trim();
  restored.edit(EditCommand.Undo, restored.current().selection);
  restored.edit(EditCommand.Undo, restored.current().selection);
  const leftText = restored.toMarkdown().trim();
  restored.edit(EditCommand.Undo, restored.current().selection);

  // B is the checkpoint. C appends one frame after the conflict.
  equal(new DataView(savedBytes.buffer, savedBytes.byteOffset).getUint32(28, true), 1);
  equal(leftText, "A");
  equal(restored.toMarkdown().trim(), "");
  equal(text.length, 3);
  equal(text.includes("A") && text.includes("B") && text.includes("C"), true);
}

async function leavingAndRejoiningKeepsTheReplica() {
  const editor = await loadMarkdown("./stratalith.wasm");
  const target = new Uint8Array(16);
  insert(editor, "A");
  const first = editor.sharing.joinRelay(target);
  const before = editor.sharing.operation(0);

  first.leave();
  insert(editor, "B");
  const second = editor.sharing.joinRelay(target);
  editor.edit(EditCommand.Undo, editor.current().selection);

  equal(editor.toMarkdown().trim(), "A");
  equal(editor.sharing.operation(0), before);
  equal(second.subscribe().length > 0, true);
}

async function relayPreservesEditorOnDraftRestore() {
  let draft = new Uint8Array();
  const local = await loadMarkdown("./stratalith.wasm", (read) => {
    draft = new Uint8Array(read());
  });
  insert(local, "draft");
  const shared = await loadMarkdown("./stratalith.wasm");
  const peer = shared.sharing.joinRelay(new Uint8Array(16));
  insert(shared, "live");

  let failure;
  try {
    shared.restoreDraft(draft);
  } catch (error) {
    failure = String(error);
  }

  equal(failure, "Error: Cannot restore a draft during a relay session");
  equal(shared.toMarkdown().trim(), "live");
  equal(peer.subscribe().length > 0, true);
}

async function slashFixture() {
  const { editor, host } = await fixture(() => undefined);
  input(editor, "insertText", "/");
  const search = document.querySelector("input[aria-label='Slash command']");
  if (!(search instanceof HTMLInputElement)) {
    throw new Error("Missing slash search");
  }
  return { editor, host, search };
}

async function cancelSlash() {
  const { editor, host, search } = await slashFixture();

  search.dispatchEvent(new KeyboardEvent("keydown", { key: "Escape" }));
  const result = host.toMarkdown();

  equal(result, "");
  equal(document.activeElement === editor, true);
  equal(search.isConnected, false);
}

async function selectSlashWithArrow() {
  const { host, search } = await slashFixture();

  search.dispatchEvent(new KeyboardEvent("keydown", { key: "ArrowDown" }));
  search.dispatchEvent(new KeyboardEvent("keydown", { key: "Enter" }));
  const result = host.toMarkdown();

  equal(result, "## \n");
}

async function clickSlash() {
  const { host, search } = await slashFixture();
  search.value = "すうしき";
  search.dispatchEvent(new InputEvent("input"));
  const button = search.parentElement?.querySelector("button");

  button?.click();
  const result = host.toMarkdown();

  equal(result, "$$\n\n$$\n");
}

async function composeSlash() {
  const { editor, host, search } = await slashFixture();
  const before = host.current();

  search.value = "数式　";
  search.dispatchEvent(new InputEvent("input"));
  search.dispatchEvent(
    new KeyboardEvent("keydown", { key: "Enter", isComposing: true }),
  );
  const during = host.current();
  search.dispatchEvent(new KeyboardEvent("keydown", { key: "Enter" }));
  const result = host.toMarkdown();

  equal(during, before);
  equal(result, "$$\n\n$$\n");
  equal(document.activeElement === editor, true);
}

async function slashComposition() {
  const { editor, host } = await fixture(() => undefined);

  compose(editor, "／数式　");
  const search = document.querySelector("input[aria-label='Slash command']");
  search?.dispatchEvent(new KeyboardEvent("keydown", { key: "Enter" }));
  const result = host.toMarkdown();

  equal(result, "$$\n\n$$\n");
}

async function slashMenuContracts() {
  await slashComposition();
  await composeSlash();
  await cancelSlash();
  await selectSlashWithArrow();
  await clickSlash();
}

async function presentationContracts() {
  await customThemeWithoutBundledStyles();
  await sharedTheme();
  await extensionStyles();
  await gfmListRendering();
  await toggleTask();
  await taskClipboard();
}

async function directImportKeepsTheSameReceiptsWhenJoining() {
  const author = await loadMarkdown("./stratalith.wasm");
  const reader = await loadMarkdown("./stratalith.wasm");
  const target = new Uint8Array(16);
  insert(author, "A");
  const operation = author.sharing.operation(0) ?? new Uint8Array();
  const expected = author.sharing.joinRelay(target).subscribe();

  reader.sharing.applyRemote(operation);
  reader.sharing.applyRemote(operation);
  const actual = reader.sharing.joinRelay(target).subscribe();

  equal(actual, expected);
}

async function reopenDraft(id: string) {
  let saving: Promise<void> | undefined;
  const editor = await loadMarkdown("./stratalith.wasm", (capture) => {
    saving = draft.save(capture, editor.mergeDraft);
  });
  const draft = await openDraft(id, editor);
  return { editor, saved: () => saving };
}

async function legacyDraftRetainsNewUndoHistory() {
  const id = crypto.randomUUID();
  const draft = await openDraft(id);
  const header = new Uint8Array(28);
  const original = await loadMarkdown("./stratalith.wasm", (capture) => {
    header.set(capture(0).subarray(0, 28));
  });
  insert(original, "first");
  const operation = original.sharing.operation(0);
  if (!operation) {
    throw new Error("Missing operation");
  }
  const legacy = new Uint8Array(32 + operation.length);
  legacy.set(header);
  legacy[3] = 1;
  new DataView(legacy.buffer).setUint32(28, operation.length, true);
  legacy.set(operation, 32);
  await draft.save(() => legacy, original.mergeDraft);

  const migrated = await reopenDraft(id);
  insert(migrated.editor, " second");
  await migrated.saved();
  const reopened = await reopenDraft(id);
  reopened.editor.edit(EditCommand.Undo, reopened.editor.current().selection);
  await reopened.saved();
  const undone = await reopenDraft(id);
  undone.editor.edit(EditCommand.Redo, undone.editor.current().selection);
  await undone.saved();
  const restored = await reopenDraft(id);

  equal(reopened.editor.toMarkdown().trim(), "first");
  equal(restored.editor.toMarkdown().trim(), "first second");
  equal(restored.editor.sharing.operation(0), operation);
}

async function checkpointKeepsTheIncrementalTail() {
  const id = crypto.randomUUID();
  const first = await reopenDraft(id);
  insert(first.editor, "a");
  await first.saved();

  insert(first.editor, "b");
  const transaction = first.saved();
  for (let index = 1; index < 512; index += 1) {
    insert(first.editor, "b");
  }
  const sameTransaction = first.saved() === transaction;
  await first.saved();
  insert(first.editor, "c");
  await first.saved();
  const saved = await openDraft(id);
  const snapshot = saved.snapshot ?? new Uint8Array();
  const restored = await reopenDraft(id);
  restored.editor.edit(EditCommand.Undo, restored.editor.current().selection);
  await restored.saved();

  equal(sameTransaction, true);
  equal(new DataView(snapshot.buffer, snapshot.byteOffset).getUint32(28, true), 513);
  equal(restored.editor.toMarkdown().trim(), "a" + "b".repeat(512));
}

async function uploadWaitsForTheTransport() {
  const markdown = await loadMarkdown("./stratalith.wasm");
  const element = document.createElement("div");
  document.body.append(element);
  const mounted = attachEditor(element, markdown, (error) => {
    throw error;
  });
  let ready = false;
  const uploads: Uint8Array[] = [];
  const peer = mounted.sharing.joinRelay(
    new Uint8Array(16),
    (frame) => uploads.push(frame),
    () => ready,
  );
  mounted.focus();

  input(element, "insertText", "a");
  input(element, "insertText", "b");
  const waiting = uploads.length;
  ready = true;
  peer.resumeUploads();
  peer.resumeUploads();
  peer.leave();
  mounted.destroy();
  element.remove();

  equal(waiting, 0);
  equal(uploads.length, 1);
  equal(markdown.toMarkdown().trim(), "ab");
}

async function blockedUploadsReadSealedPagesInOrder() {
  const source = await loadMarkdown("./stratalith.wasm");
  const destination = await loadMarkdown("./stratalith.wasm");
  const target = new Uint8Array(16);
  const sender = source.sharing.joinRelay(target);
  const receiver = destination.sharing.joinRelay(target);
  for (let index = 0; index < 530; index += 1) {
    insert(source, String(index % 10));
  }

  const counts = [];
  for (let frame = sender.nextUpload(); frame.length; frame = sender.nextUpload()) {
    receiver.receive(frame, destination.current().selection);
    counts.push(destination.toMarkdown().trim().length);
  }

  equal(counts, [256, 512, 530]);
  equal(destination.toMarkdown(), source.toMarkdown());
  equal(destination.sharing.operation(0), source.sharing.operation(0));
  equal(destination.sharing.operation(529), source.sharing.operation(529));
}

async function deferredHistoryKeepsInputInOrder() {
  const id = crypto.randomUUID();
  const first = await reopenDraft(id);
  for (let index = 0; index < 513; index += 1) {
    insert(first.editor, "a");
  }
  await first.saved();
  const reads: number[] = [];
  const deferred: number[] = [];
  const editor = await loadMarkdown("./stratalith.wasm");
  await openDraft(id, {
    ...editor,
    beginDraft(metadata) {
      const reader = editor.beginDraft(metadata);
      return {
        ...reader,
        finish(start, undo, suffix, pages) {
          for (const [index, load] of pages) {
            deferred.push(index);
            pages.set(index, () => {
              reads.push(index);
              return load();
            });
          }
          reader.finish(start, undo, suffix, pages);
        },
      };
    },
  });
  const element = document.createElement("div");
  element.contentEditable = "true";
  document.body.append(element);
  const errors: unknown[] = [];
  const mounted = attachEditor(element, editor, (error) => errors.push(error));
  mounted.focus();
  const completed = new Promise<void>((resolve) => {
    let count = 0;
    mounted.sharing.onLocalOperations(() => {
      count += 1;
      if (count === 3) {
        resolve();
      }
    });
  });

  input(element, "historyUndo");
  const beforeCrossing = reads.slice();
  input(element, "historyUndo");
  input(element, "insertText", "X");
  await completed;
  mounted.destroy();
  element.remove();

  equal(errors, []);
  equal(deferred, [0, 1]);
  equal(beforeCrossing, []);
  equal(reads, [1]);
  equal(editor.toMarkdown().trim(), "a".repeat(511) + "X");
}

async function changedPagesRetainOldUndoAndDiscardAbandonedRedo() {
  const id = crypto.randomUUID();
  const first = await reopenDraft(id);
  for (let index = 0; index < 520; index += 1) {
    insert(first.editor, "a");
  }
  await first.saved();
  const before = first.editor.sharing.operation(0);
  const restored = await reopenDraft(id);

  for (let index = 0; index < 260; index += 1) {
    await restored.editor.prepareHistory(EditCommand.Undo);
    restored.editor.edit(EditCommand.Undo, restored.editor.current().selection);
  }
  await restored.saved();
  const undone = await reopenDraft(id);
  undone.editor.edit(EditCommand.Redo, undone.editor.current().selection);
  insert(undone.editor, "X");
  // A second checkpoint must drop the abandoned redo page in IndexedDB.
  for (let index = 0; index < 256; index += 1) {
    undone.editor.edit(
      EditCommand.ReplaceRange,
      undone.editor.current().selection,
      "b",
      index,
    );
  }
  await undone.saved();
  const branch = await reopenDraft(id);
  branch.editor.edit(EditCommand.Redo, branch.editor.current().selection);
  await branch.saved();

  equal(branch.editor.sharing.operation(0), before);
  equal(branch.editor.toMarkdown().trim(), "a".repeat(261) + "X" + "b".repeat(256));
}

async function simultaneousFirstOpenSharesOneSeed() {
  const id = crypto.randomUUID();
  const open = async () => {
    const editor = await loadMarkdown("./stratalith.wasm");
    const draft = await openDraft(id, editor, () => insert(editor, "seed"));
    return { editor, draft };
  };
  const [left, right] = await Promise.all([open(), open()]);
  const before = left.editor.sharing.operation(0);

  insert(left.editor, "A");
  insert(right.editor, "B");
  await Promise.all(
    [left, right].map(({ editor, draft }) =>
      draft.save(editor.captureDraft, editor.mergeDraft),
    ),
  );
  const reopened = await reopenDraft(id);

  equal(right.editor.sharing.operation(0), before);
  equal(reopened.editor.sharing.operation(0), before);
  equal(reopened.editor.captureDraft.count(), 3);
  equal(reopened.editor.toMarkdown().trim().length, 6);
}

async function concurrentDraftRolloverKeepsLateWrites() {
  const id = crypto.randomUUID();
  const [first, second, third] = await Promise.all([
    reopenDraft(id),
    reopenDraft(id),
    reopenDraft(id),
  ]);
  insert(first.editor, "A");
  await first.saved();
  insert(second.editor, "B");
  await second.saved();

  for (let index = 0; index < 256; index += 1) {
    insert(second.editor, "x");
  }
  await second.saved();
  insert(third.editor, "C");
  await third.saved();
  insert(second.editor, "D");
  await second.saved();
  const joined = await reopenDraft(id);
  const text = joined.editor.toMarkdown().trim();
  joined.editor.edit(EditCommand.Undo, joined.editor.current().selection);
  await joined.saved();
  const saved = await openDraft(id);
  const reopened = await reopenDraft(id);

  equal(text.length, 260);
  equal(
    ["A", "B", "C", "D", "x".repeat(256)].every((part) => text.includes(part)),
    true,
  );
  equal(saved.snapshot?.[3], 5);
  equal(reopened.editor.toMarkdown().trim().includes("D"), false);
}

function paragraphNodes(items: string[]): State["nodes"] {
  return items.map((value) => ({
    kind: "paragraph",
    children: [{ kind: "text", value, children: [] }],
  }));
}

function compareRevisions() {
  const repeated = Array.from({ length: 500 }, () => "same");
  const saved = paragraphNodes(["A", "B", ...repeated, "C", "D", "F"]);
  const current = paragraphNodes(["A", "new", ...repeated, "C", "F", "G"]);

  const changes = blockChanges(saved, current);
  const highlighted = highlightText("うみ🌊と家族👩‍👩‍👧", "うみ🏖️と家族👨‍👨‍👧");

  equal(changes, [
    { saved: { start: 1, end: 2 }, current: { start: 1, end: 2 } },
    { saved: { start: 503, end: 504 }, current: { start: 503, end: 503 } },
    { saved: { start: 505, end: 505 }, current: { start: 504, end: 505 } },
  ]);
  equal(
    [...highlighted.saved.querySelectorAll("mark")].map((part) => part.textContent),
    ["🌊", "👩‍👩‍👧"],
  );
  equal(
    [...highlighted.current.querySelectorAll("mark")].map((part) => part.textContent),
    ["🏖️", "👨‍👨‍👧"],
  );
  equal(blockChanges(saved, saved), []);
}

async function namedVersionsSurviveCheckpointReplacement() {
  const id = crypto.randomUUID();
  const editor = await loadMarkdown("./stratalith.wasm");
  const draft = await openDraft(id, editor, () => insert(editor, "前書き"));
  const first = editor.current().nodes;
  const revision = draft.revision();
  const saved = await draft.versions.add("  初稿  ", editor.version());
  equal(draft.revision(), revision);
  const stale = await openDraft(id);

  for (let index = 0; index < 300; index++) {
    insert(editor, "文");
  }
  await draft.save(editor.captureDraft, editor.mergeDraft);
  draft.close();
  const reopened = await openDraft(id);
  const versions = await reopened.versions.list();

  equal(versions.length, 1);
  equal(versions[0].name, "初稿");
  equal(versionNodes(new Uint8Array(await versions[0].content.arrayBuffer())), first);
  const outdated = await Promise.allSettled([
    stale.versions.add("stale", editor.version()),
    stale.versions.remove(saved),
  ]);
  equal(
    outdated.map((result) => result.status),
    ["rejected", "rejected"],
  );
  equal((await reopened.versions.list()).length, 1);
  stale.close();
  reopened.close();
}

async function deletingADraftRemovesOnlyItsNamedVersions() {
  const editor = await loadMarkdown("./stratalith.wasm");
  const id = crypto.randomUUID();
  const original = await openDraft(id, editor, () => insert(editor, "first"));
  const other = await openDraft(id + "2", editor, () => insert(editor, "second"));
  await original.versions.add("before", editor.version());
  await other.versions.add("before", editor.version());

  let removed = false;
  await deleteDraft(id, () => {
    removed = true;
  });
  const late = await Promise.allSettled([
    original.versions.add("late", editor.version()),
  ]);

  equal(removed, true);
  equal(late[0].status, "rejected");
  equal(await original.versions.list(), []);
  equal((await other.versions.list()).length, 1);
  original.close();
  other.close();
}

async function versionPreviewPreservesTheOpenDraft() {
  const editor = await loadMarkdown("./stratalith.wasm");
  editor.edit(
    EditCommand.Paste,
    editor.current().selection,
    "# 改稿\n\n| a |\n| --- |\n| b |",
  );
  const first = editor.current().nodes;
  const count = editor.captureDraft.count();
  editor.edit(EditCommand.ClearDocument, editor.current().selection);
  insert(editor, "later");
  editor.edit(EditCommand.Undo, editor.current().selection);
  const saved = editor.captureDraft();

  const earlier = editor.version(count);
  const current = editor.version();

  equal(versionNodes(earlier), first);
  equal(versionNodes(current), editor.current().nodes);
  equal(editor.captureDraft(), saved);
  editor.edit(EditCommand.Redo, editor.current().selection);
  equal(editor.toMarkdown(), "later\n");
  equal(versionNodes(earlier), first);
}

async function restoreOnlyTheChosenBlocks() {
  const markdown = await loadMarkdown("./stratalith.wasm");
  markdown.edit(
    EditCommand.Paste,
    markdown.current().selection,
    "Old\n\n| a |\n| --- |\n| b |\n\nLast",
  );
  const version = markdown.version();
  const original = markdown.current().nodes;
  markdown.edit(EditCommand.ClearDocument, markdown.current().selection);
  markdown.edit(EditCommand.Paste, markdown.current().selection, "New\n\nKeep");
  const before = markdown.current();
  const editor = document.createElement("div");
  document.body.replaceChildren(editor);
  const mounted = attachEditor(editor, markdown, reportError, {
    renderExtension: renderExtensions(markdown.preview),
    renderInline,
  });
  const restoreTable = {
    version,
    operationCount: markdown.captureDraft.count(),
    current: { start: 1, end: 1 },
    saved: { start: 1, end: 2 },
  };

  const restored = await mounted.replaceBlocks(restoreTable);

  equal(restored, true);
  equal(markdown.current().nodes, [before.nodes[0], original[1], before.nodes[1]]);
  equal(editor.querySelector("td")?.textContent, "b");
  equal(await mounted.replaceBlocks(restoreTable), false);
  equal(markdown.captureDraft.count(), restoreTable.operationCount + 1);
  input(editor, "historyUndo");
  equal(markdown.current(), before);
  input(editor, "historyRedo");
  equal(editor.querySelectorAll("table").length, 1);
  mounted.destroy();
}

async function persistenceContracts() {
  compareRevisions();
  await versionPreviewPreservesTheOpenDraft();
  await namedVersionsSurviveCheckpointReplacement();
  await deletingADraftRemovesOnlyItsNamedVersions();
  await restoreOnlyTheChosenBlocks();
  await simultaneousFirstOpenSharesOneSeed();
  await concurrentDraftRolloverKeepsLateWrites();
  await checkpointKeepsTheIncrementalTail();
  await changedPagesRetainOldUndoAndDiscardAbandonedRedo();
  await deferredHistoryKeepsInputInOrder();
  await uploadWaitsForTheTransport();
  await blockedUploadsReadSealedPagesInOrder();
  await legacyDraftRetainsNewUndoHistory();
  await directImportKeepsTheSameReceiptsWhenJoining();
  await concurrentDraftSavesKeepBothOfflineBranches();
  await leavingAndRejoiningKeepsTheReplica();
  await localDraftKeepsOperationsWhenShared();
  await relayPreservesEditorOnDraftRestore();
}

function completionContracts() {
  equal(suggestionText("できません。", "取り消すことが", false), "できません。");
  equal(suggestionText(" world\nNext", "Hello", false), " world");
  equal(suggestionText("大阪 | 余分な列", "", true), "大阪");
  equal(suggestionText(" **本文**", "例文の", false), "");
  equal(suggestionText("、確認しました。", "先ほど、", false), "");
  equal(suggestionText(" Hello, everyone", "Hello", false), "");
  equal(suggestionText("、日本語の例文を書いてください。", "彼は", false), "");
  equal(suggestionText("います�", "お世話になって", false), "");
  equal(suggestionText("ますますます。", "進めて", false), "");
  equal(suggestionText("、2027年4月です。", "配布予定は", false), "");
  equal(suggestionText("１４時からです。", "会議は", false), "");
  equal(suggestionText(" https://example.com", "Source", false), "");
  equal(suggestionText("です。", "手順を見ながら", false), "");
}

async function continuationContracts() {
  completionContracts();
  const runtime = {
    LogitsProcessorList: class extends Array<Processor> {},
    StoppingCriteriaList: class extends Array<Criterion> {},
  };
  const vocabulary = ["", "ありがとう", "ありがとうございます", "明日", "。"];
  const tokenizer = {
    get_vocab: () => new Map(vocabulary.map((word, index) => [word, index])),
    decode: (ids: number[]) => vocabulary[ids[0]],
    encode: (text: string) => {
      if (text.endsWith("ありがとう")) {
        return [1];
      }
      return [3];
    },
  };
  const outputs = ["ありがとうございます。次", "別の単語", "まで。", "まで。"];
  const inputs: string[] = [];
  const generate: Generator = Object.assign(
    (prefix: string, options: Parameters<Generator>[1]) => {
      inputs.push(prefix);
      const processors = options.logits_processor;
      const stops = options.stopping_criteria;
      if (
        !(
          processors instanceof runtime.LogitsProcessorList &&
          stops instanceof runtime.StoppingCriteriaList
        )
      ) {
        throw new Error("Expected generation controls");
      }
      equal(stops[0]([[1n], [2n, 4n]]), [false, true]);
      const [first] = processors;
      if (first && prefix === "明日") {
        first([], { data: Float32Array.of(0, 3, 5, 5.01, 2) });
      } else if (first) {
        const scores = { data: Float32Array.of(0, 3, 5, 6, 2) };
        equal(Array.from(first([], scores).data), [
          -Infinity,
          3,
          5,
          -Infinity,
          -Infinity,
        ]);
        const next = { data: Float32Array.of(0, 3, 5, 6, 2) };
        equal(Array.from(first([], next).data), [0, 3, 5, 6, 2]);
      }
      return Promise.resolve([{ generated_text: outputs.shift() ?? "" }]);
    },
    { tokenizer },
  );
  const continueText = continuationFor(runtime, generate);

  equal(await continueText("今日はありがとう", 16), "ございます。");
  equal(await continueText("今日はありがとう", 16), "");
  equal(await continueText("明日", 16), "まで。");
  equal(await continueText("明日", 16, true), "");
  equal(inputs, ["今日は", "今日は", "明日", "明日"]);
}

async function linkContracts() {
  const local = await loadMarkdown("./stratalith.wasm");
  equal(local.sharing.operation(0), null);
  const label: DocumentSelection = [0, 3, 0, 1, 0];
  insert(local, "前🌊景後");
  const before = local.captureDraft.count();

  equal(local.edit(EditCommand.SetLink, label, "data:text/plain,hidden"), null);
  equal(local.edit(EditCommand.RemoveLink, label), null);
  equal(local.captureDraft.count(), before);
  local.edit(EditCommand.SetLink, label, "https://example.org/map");

  equal(local.toMarkdown(), "前[🌊景](<https://example.org/map>)後\n");
  equal(local.current().selection, label);
  local.edit(EditCommand.SetLink, label, "https://example.org/new");
  equal(local.toMarkdown(), "前[🌊景](<https://example.org/new>)後\n");
  local.edit(EditCommand.RemoveLink, label);
  equal(local.toMarkdown(), "前🌊景後\n");
  local.edit(EditCommand.Undo, label);
  equal(local.toMarkdown(), "前[🌊景](<https://example.org/new>)後\n");
  await staleLinkLabel();
}

async function staleLinkLabel() {
  const markdown = await loadMarkdown("./stratalith.wasm");
  const editor = document.createElement("div");
  document.body.replaceChildren(editor);
  const mounted = attachEditor(editor, markdown, reportError);
  input(editor, "insertText", "Selected");
  const paragraph = editor.querySelector("p");
  if (!paragraph) {
    throw new Error("Missing label");
  }
  const selection = document.createRange();
  selection.selectNodeContents(paragraph);
  const apply = mounted.prepareLink(new StaticRange(selection));

  input(editor, "insertText", " text");

  equal(await apply?.("https://example.org/"), false);
  equal(markdown.toMarkdown(), "Selected text\n");
  mounted.destroy();
}

async function run() {
  await continuationContracts();
  await persistenceContracts();
  await slashMenuContracts();
  await linkContracts();
  await presentationContracts();
  await sharedShortcutPublishesEveryLocalOperation();
  await remoteSplitPreservesCaret();

  await sharedHeading();
  await tableContracts();
  await headingShortcutHistory();
  await destroyDetachesInput();
  await duplicateAttachmentIsRejected();
  await remountAcceptsInput();
  await restoredCursorMotions();
  await emojiDeletion("deleteContentBackward", 5);
  await emojiDeletion("deleteContentForward", 1);
  await emojiDeletion("deleteContentBackward", 5, () => []);
  await formattedCut();
  await orderedListClipboard();
  await codeClipboard();
  await editAcrossCodeAndParagraph();
  await pasteContracts();
  await nonCancelableReplacement();

  await replacement((editor) => input(editor, "insertText", "€"));
  await replacement((editor) => clipboard(editor, "paste", "€"));
  await replacement((editor) => compose(editor, "€"));
  await deletion("deleteWordBackward");
  await deletion("deleteSoftLineBackward");
  await backspace();
  await keyboardContracts();
  await cancellation();
  await incrementalRender();
  await copy(
    (markdown) => {
      insert(markdown, "#");
      insert(markdown, " ");
    },
    (editor) => document.getSelection()?.setBaseAndExtent(editor, 0, editor, 1),
    [0, 0, 0, 1, 0],
    "# ",
  );
  await copy(
    (markdown) => {
      insert(markdown, "line");
      markdown.edit(EditCommand.HardBreak, markdown.current().selection);
    },
    (editor) => document.getSelection()?.setBaseAndExtent(editor, 0, editor, 1),
    [0, 0, 0, 5, 0],
    "line\\\n",
  );
  await copy(
    (markdown) => {
      insert(markdown, "abc");
      markdown.edit(EditCommand.Enter, markdown.current().selection);
      insert(markdown, "def");
    },
    (editor) =>
      document
        .getSelection()
        ?.setBaseAndExtent(nodeAt(editor, "p"), 1, nodeAt(editor, "p:last-child"), 0),
    [0, 1, 1, 0, 0],
    "bc\n\n",
  );
  await copy(
    (markdown) => {
      insert(markdown, "-");
      insert(markdown, " ");
      insert(markdown, "outer");
      markdown.edit(EditCommand.Enter, markdown.current().selection);
      insert(markdown, "inner");
      markdown.edit(EditCommand.Indent, markdown.current().selection);
    },
    (editor) =>
      document
        .getSelection()
        ?.setBaseAndExtent(nodeAt(editor, "li li p"), 5, nodeAt(editor, "li p"), 0),
    [5, 5, 2, 0, 1],
    "- outer\n  - inner",
  );
  coordinates([1, 0, 0, 1, 2], "P", 2);
  coordinates([0, 1, 0, 1, 0], "STRONG", 0);
  coordinates([0, 1, 0, 1, 3], "P", 2);
}

try {
  await run();
  document.body.textContent = "PASS";
} catch (error) {
  document.body.textContent = String(error);
  throw error;
}
