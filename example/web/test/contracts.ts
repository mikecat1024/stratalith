import { mountEditor } from "../../../packages/browser/src/index.js";
import { attachEditor } from "../../../packages/browser/src/editor.js";
import {
  type DocumentSelection,
  EditCommand,
  loadMarkdown,
} from "../../../packages/browser/src/markdown.js";
import { renderEditableDocument } from "../../../packages/browser/src/rich-text.js";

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
  const { editor } = await fixture((markdown) => {
    insert(markdown, "keep");
    markdown.edit(EditCommand.Enter, markdown.current().selection);
    insert(markdown, "edit");
  });
  const first = editor.firstElementChild!;
  const unchanged = nodeAt(editor, "p");
  const edited = nodeAt(editor, "p:last-child");
  document.getSelection()?.setBaseAndExtent(edited, 4, edited, 4);
  input(editor, "insertText", "字");
  equal(editor.textContent, "keepedit字");
  equal(editor.firstElementChild === first && first.firstChild === unchanged, true);

  // When the browser applies a mutation itself, restore all affected DOM from the engine.
  unchanged.data = "outside the engine";
  editor.dispatchEvent(new InputEvent("input", { inputType: "insertText", data: "!" }));
  equal(editor.textContent, "keepedit字!");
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
    markdown.edit(EditCommand.Paste, markdown.current().selection, "1. First\n2. Second\n3. Third"),
  );
  const first = nodeAt(editor, "li:first-child p");
  const last = nodeAt(editor, "li:last-child p");
  document.getSelection()?.setBaseAndExtent(last, last.length, first, 0);

  const copied = clipboard(editor, "copy");
  const cut = clipboard(editor, "cut");

  equal(copied, "1. First\n2. Second\n3. Third");
  equal(cut, "1. First\n2. Second\n3. Third");
  clipboard(editor, "paste", cut);
  const items = () => Array.from(editor.querySelectorAll("ol > li"), (item) => item.textContent);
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
    markdown.edit(EditCommand.Paste, markdown.current().selection, "Before\n\n```rs\na😀z\n```"),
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

function requireSharing<Sharing>(editor: { sharing: Sharing | undefined }): Sharing {
  if (!editor.sharing) {
    throw new Error("Expected a sync-enabled Wasm module");
  }
  return editor.sharing;
}

async function sharedHeading() {
  const source = await loadMarkdown("./stratalith-sync.wasm");
  const element = document.createElement("div");
  document.body.replaceChildren(element);
  const peer = await mountEditor(element, { wasmUrl: "./stratalith-sync.wasm" });
  const receiver = requireSharing(peer);
  requireSharing(source).startSharing(new Uint8Array(16).fill(1));
  receiver.startSharing(new Uint8Array(16).fill(2));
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

async function remoteSplitPreservesCaret() {
  const source = await loadMarkdown("./stratalith-sync.wasm");
  const element = document.createElement("div");
  document.body.replaceChildren(element);
  const peer = await mountEditor(element, { wasmUrl: "./stratalith-sync.wasm" });
  const origin = requireSharing(source);
  const receiver = requireSharing(peer);
  origin.startSharing(new Uint8Array(16).fill(1));
  const batches: (readonly Uint8Array[])[] = [];
  receiver.startSharing(new Uint8Array(16).fill(2), (batch) => batches.push(batch));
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
  const editor = await mountEditor(element, { wasmUrl: "./stratalith-sync.wasm" });
  const batches: number[] = [];
  requireSharing(editor).startSharing(new Uint8Array(16).fill(1), (batch) =>
    batches.push(batch.length),
  );

  input(element, "historyUndo");
  input(element, "insertText", "# ");
  input(element, "historyUndo");
  input(element, "historyRedo");

  equal(batches, [2, 1, 1]);
  equal(element.querySelector("h1")?.textContent, "");
  editor.destroy();
}

// The browser can reopen a tree deeper than the Markdown adapter accepts.
function deepDraft(markdown: Markdown) {
  const depth = 8192;
  const selection: DocumentSelection = [depth, 0, depth, 0, 3];
  const bytes = new Uint8Array(20 + 5 * depth + 9);
  const view = new DataView(bytes.buffer);
  selection.forEach((value, i) => view.setUint32(i * 4, value, true));
  for (let i = 0; i < depth; i++) {
    // A sibling count of one followed by a quote tag.
    bytes.set([1, 0, 0, 0, 1], 20 + i * 5);
  }
  // One empty paragraph with no children.
  bytes[20 + depth * 5] = 1;
  markdown.restoreDraft(bytes);
  const state = markdown.current();
  equal(state.selection, selection);
  let nodes = state.nodes;
  for (let i = 0; i < depth; i++) {
    if (nodes.length !== 1 || nodes[0].kind !== "quote") {
      throw new Error(`Missing quote at depth ${i}`);
    }
    nodes = nodes[0].children;
  }
  equal(nodes, [{ kind: "paragraph", children: [] }]);
}

async function run() {
  const local = await loadMarkdown("./stratalith.wasm");
  equal(local.sharing, undefined);
  deepDraft(local);
  await sharedShortcutPublishesEveryLocalOperation();
  await remoteSplitPreservesCaret();

  await sharedHeading();
  await headingShortcutHistory();
  await destroyDetachesInput();
  await remountAcceptsInput();
  await emojiDeletion("deleteContentBackward", 5);
  await emojiDeletion("deleteContentForward", 1);
  await emojiDeletion("deleteContentBackward", 5, () => []);
  await formattedCut();
  await orderedListClipboard();
  await codeClipboard();
  await editAcrossCodeAndParagraph();
  await structuredPaste((editor, text) => clipboard(editor, "paste", text));
  await structuredPaste((editor, text) => input(editor, "insertFromPaste", text));
  await nonCancelableReplacement();

  await replacement((editor) => input(editor, "insertText", "€"));
  await replacement((editor) => clipboard(editor, "paste", "€"));
  await replacement((editor) => compose(editor, "€"));
  await deletion("deleteWordBackward");
  await deletion("deleteSoftLineBackward");
  await backspace();
  await enterBindings("insertParagraph", EditCommand.Enter);
  await enterBindings("insertLineBreak", EditCommand.HardBreak);
  await tabBindings();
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
