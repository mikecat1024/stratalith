import {
  type DocumentSelection,
  type MarkdownNode,
  blockSelectionTag,
} from "./wasm.js";

export type RenderExtensionInline = (
  node: Extract<MarkdownNode, { kind: "extensionInline" }>,
) => HTMLElement | undefined;

export type RenderExtensionBlock = (
  node: Extract<MarkdownNode, { kind: "extensionBlock" }>,
  children: HTMLElement[],
) => HTMLElement | undefined;

/** Mark a rendered extension or a sub-element targeted by its registered rules. */
export function markExtension(
  element: HTMLElement,
  node: Extract<MarkdownNode, { kind: "extensionBlock" | "extensionInline" }>,
  part?: string,
) {
  const attributes = {
    extensionInline: "data-extension-inline",
    extensionBlock: "data-extension-block",
  };
  element.setAttribute(attributes[node.kind], node.id);
  element.setAttribute("data-extension-data", node.data);
  if (part !== undefined) {
    element.setAttribute("data-extension-part", part);
  }
}

const inlineBoundary = "\u200b";

const inlineFormatting = "b, strong, i, em, a, code";

function createInlineBoundary() {
  const boundary = document.createElement("span");
  boundary.dataset.inlineBoundary = "";
  boundary.textContent = inlineBoundary;
  return boundary;
}

function inlineBoundaryLength(text: Text): number {
  if (
    text.parentElement?.hasAttribute("data-inline-boundary") &&
    text.previousSibling === null &&
    text.data.startsWith(inlineBoundary)
  ) {
    return inlineBoundary.length;
  }
  return 0;
}

const containerTags = {
  paragraph: "p",
  quote: "blockquote",
  bullet: "ul",
  ordered: "ol",
  item: "li",
  strong: "strong",
  emphasis: "em",
} as const;

export function safeUrl(value: string, image = false): boolean {
  try {
    const { protocol } = new URL(value, document.baseURI);
    return (
      protocol === "https:" ||
      protocol === "http:" ||
      (!image && protocol === "mailto:")
    );
  } catch {
    return false;
  }
}

interface RenderOptions {
  renderImage?: (image: HTMLImageElement, url: string) => HTMLElement;
  renderInline?: RenderExtensionInline;
  renderExtension?: RenderExtensionBlock;
  /** Show destinations as text without loading remote images or enabling links. */
  showUrls?: boolean;
}

function containerElement(
  tag: string,
  node: MarkdownNode,
  options: RenderOptions,
): HTMLElement {
  const result = document.createElement(tag);
  if (node.kind === "ordered" || node.kind === "bullet") {
    result.dataset.tight = String(node.tight);
  }
  if (node.kind === "ordered") {
    result.setAttribute("start", String(node.start));
    const digits = String(node.start + node.children.length - 1).length;
    result.style.setProperty("--stratalith-marker-width", `${digits}ch`);
  }
  result.append(...node.children.map((child) => renderNode(child, options)));
  return result;
}

function imageDescription(nodes: MarkdownNode[]): string {
  return nodes
    .map((node) => {
      switch (node.kind) {
        case "text":
        case "code":
          return node.value;
        case "softBreak":
        case "hardBreak":
          return " ";
        default:
          return imageDescription(node.children);
      }
    })
    .join("");
}

function imageElement(
  node: Extract<MarkdownNode, { kind: "image" | "link" }>,
  options: RenderOptions,
) {
  const image = document.createElement("img");
  image.alt = imageDescription(node.children);
  if (node.title !== null) {
    image.title = node.title;
  }
  if (safeUrl(node.url, true)) {
    if (options.renderImage) {
      const result = options.renderImage(image, node.url);
      result.contentEditable = "false";
      result.setAttribute("data-markdown-image", "");
      return result;
    } else {
      image.setAttribute("src", node.url);
    }
  }
  return image;
}

function renderDestination(
  node: Extract<MarkdownNode, { kind: "image" | "link" }>,
  options: RenderOptions,
) {
  if (options.showUrls) {
    let prefix = "";
    if (node.kind === "image") {
      prefix = "!";
    }
    let title = "";
    if (node.title !== null) {
      title = ` "${node.title}"`;
    }
    return document.createTextNode(
      `${prefix}[${imageDescription(node.children)}](${node.url}${title})`,
    );
  }
  if (node.kind === "image") {
    return imageElement(node, options);
  }
  const link = containerElement("a", node, options);
  if (safeUrl(node.url)) {
    link.setAttribute("href", node.url);
  } else {
    // Keep the original destination editable without making it navigable.
    link.dataset.linkUrl = node.url;
  }
  if (node.title !== null) {
    link.title = node.title;
  }
  return link;
}

// oxlint-disable-next-line complexity -- Each Markdown kind has a DOM representation.
function renderNode(node: MarkdownNode, options: RenderOptions): Node {
  switch (node.kind) {
    case "text":
      return document.createTextNode(node.value);
    case "heading":
      return containerElement(`h${node.level}`, node, options);
    case "paragraph":
    case "quote":
    case "item":
    case "strong":
    case "emphasis":
    case "bullet":
    case "ordered":
      return containerElement(containerTags[node.kind], node, options);
    case "rule":
      return document.createElement("hr");
    case "codeBlock": {
      const pre = document.createElement("pre");
      pre.dataset.codeBlock = "";
      pre.textContent = node.value;
      // Keep the final empty line reachable by native caret movement.
      if (node.value.endsWith("\n")) {
        pre.append(document.createElement("br"));
      }
      if (node.language !== null) {
        pre.dataset.language = node.language;
      }
      return pre;
    }
    case "extensionInline": {
      const custom = options.renderInline?.(node);
      const element = custom ?? document.createElement("span");
      if (!custom) {
        element.textContent = node.data;
      }
      markExtension(element, node);
      element.contentEditable = "false";
      return element;
    }
    case "extensionBlock": {
      const container = containerElement("div", node, options);
      if (!options.renderExtension) {
        return container;
      }
      const children = Array.from(container.children).filter(
        (element): element is HTMLElement => element instanceof HTMLElement,
      );
      const block = options.renderExtension(node, children) ?? container;
      markExtension(block, node);
      return block;
    }
    case "code": {
      const code = document.createElement("code");
      code.textContent = node.value;
      return code;
    }
    case "htmlBlock":
    case "htmlInline": {
      // Raw CommonMark HTML stays in the document as literal, inert text.
      const raw = document.createElement(
        { htmlBlock: "pre", htmlInline: "code" }[node.kind],
      );
      raw.dataset.rawHtml = node.value;
      raw.contentEditable = "false";
      raw.textContent = node.value;
      return raw;
    }
    case "softBreak":
    case "hardBreak": {
      const line = document.createElement("br");
      line.dataset.markdownBreak = node.kind;
      return line;
    }
    case "link":
    case "image":
      return renderDestination(node, options);
    default:
      throw new Error("Received invalid document data from Wasm");
  }
}

export function renderDocument(
  editor: HTMLElement,
  nodes: MarkdownNode[],
  options: RenderOptions = {},
) {
  editor.replaceChildren(...nodes.map((node) => renderNode(node, options)));
}

type Point = [Node, number];
type Endpoint = [number, number, number];

interface Span {
  start: number;
  end: number;
}

interface RenderedBlock {
  index: number;
  element: HTMLElement;
  length: number;
  copyLength: number;
  editable: boolean;
  spans: Map<Node, Span>;
}

const atom =
  "img, [data-markdown-image], [data-markdown-break], [data-raw-html], [data-extension-inline]";

function indexInline(node: Node, start: number, spans: Map<Node, Span>): number {
  let end = start;
  if (node instanceof Text) {
    end += Array.from(node.data.slice(inlineBoundaryLength(node))).length;
  } else if (node instanceof HTMLElement && node.matches(atom)) {
    end++;
  } else {
    for (const child of node.childNodes) {
      end = indexInline(child, end, spans);
    }
  }
  spans.set(node, { start, end });
  return end;
}

function inlineOffset(block: RenderedBlock, node: Node, offset: number) {
  const span = block.spans.get(node);
  if (!span) {
    return 0;
  }
  if (node instanceof Text) {
    return (
      span.start +
      Array.from(node.data.slice(inlineBoundaryLength(node), offset)).length
    );
  }
  const next = node.childNodes[offset];
  return block.spans.get(next)?.start ?? span.end;
}

// oxlint-disable-next-line complexity -- Text offsets are UTF-16, atomic inlines use child indices.
function caretPoint(block: RenderedBlock, offset: number, upstream: boolean): Point {
  let last: Point = [block.element, 0];
  for (const [node, span] of block.spans) {
    if (offset < span.start || offset > span.end) {
      continue;
    }
    if (node instanceof Text) {
      const prefix = inlineBoundaryLength(node);
      const scalarOffset = offset - span.start;
      // Equal UTF-16 and scalar lengths mean every scalar occupies one code unit.
      let units = scalarOffset;
      if (node.length - prefix !== span.end - span.start) {
        units = Array.from(node.data.slice(prefix))
          .slice(0, scalarOffset)
          .join("").length;
      }
      last = [node, prefix + units];
      if (offset < span.end || upstream || prefix) {
        return last;
      }
    } else if (node instanceof HTMLElement && node.matches(atom) && node.parentNode) {
      const index = [...node.parentNode.childNodes].indexOf(node);
      last = [node.parentNode, index + Number(offset === span.end)];
      if (offset === span.start || upstream) {
        return last;
      }
    }
  }
  return last;
}

function pointAffinity(node: Node, offset: number) {
  if (node instanceof Text) {
    return Number(offset === node.length && offset > inlineBoundaryLength(node));
  }
  return Number(
    node instanceof HTMLElement &&
      node.matches(inlineFormatting) &&
      offset > 0 &&
      offset === node.childNodes.length,
  );
}

function prepareBlock(
  node: MarkdownNode,
  element: HTMLElement,
  index: number,
): RenderedBlock {
  if (node.kind === "paragraph" || node.kind === "heading") {
    if (!element.firstChild || element.lastChild instanceof HTMLBRElement) {
      element.append(document.createElement("br"));
    } else if (
      element.lastChild instanceof HTMLElement &&
      element.lastChild.matches(inlineFormatting)
    ) {
      element.append(createInlineBoundary());
    }
  }
  const editable = ["paragraph", "heading", "codeBlock"].includes(node.kind);
  const spans = new Map<Node, Span>();
  let length = 0;
  if (editable) {
    length = indexInline(element, 0, spans);
  }
  return {
    index,
    element,
    length,
    copyLength: length || Number(node.kind !== "paragraph"),
    editable,
    spans,
  };
}

function outerEndpoint(
  blocks: RenderedBlock[],
  point: Node,
  offset: number,
  copy: boolean,
  endEdge: boolean,
): Endpoint | null {
  const next = point.childNodes[offset];
  const prev = point.childNodes[offset - 1];
  const candidates = blocks.filter((block) => copy || block.editable);
  const right = candidates.find((block) => next?.contains(block.element));
  const left = candidates.filter((block) => prev?.contains(block.element)).at(-1);
  if (left && (endEdge || !right)) {
    if (copy) {
      return [left.index, left.copyLength, 0];
    }
    return [left.index, left.length, 0];
  }
  if (right) {
    return [right.index, 0, 0];
  }
  return null;
}

function samePoint(node: Node, offset: number, point: Point) {
  return node === point[0] && offset === point[1];
}

function nativePoints(selection: Selection | StaticRange) {
  if ("anchorNode" in selection) {
    const backward =
      selection.rangeCount > 0 &&
      !selection.isCollapsed &&
      selection.getRangeAt(0).endContainer === selection.anchorNode &&
      selection.getRangeAt(0).endOffset === selection.anchorOffset;
    return {
      anchor: selection.anchorNode,
      start: selection.anchorOffset,
      focus: selection.focusNode,
      end: selection.focusOffset,
      backward,
    };
  }
  return {
    anchor: selection.startContainer,
    start: selection.startOffset,
    focus: selection.endContainer,
    end: selection.endOffset,
    backward: false,
  };
}

interface RenderedRoot {
  elements: HTMLElement[];
  key: string | undefined;
  element: HTMLElement;
  firstIndex: number;
  nextIndex: number;
  leaves: RenderedBlock[];
}

const renderedRoots = new WeakMap<HTMLElement, RenderedRoot[]>();

// An IME can change nodes outside its target range. Only reuse subtrees the
// browser left intact, even if composition was canceled or committed the same text.
export function watchComposition(editor: HTMLElement, signal: AbortSignal) {
  const dirty = new Set<Node>();
  const collect = (records: MutationRecord[]) => {
    for (const record of records) {
      let node = record.target;
      while (node !== editor && node.parentNode && node.parentNode !== editor) {
        node = node.parentNode;
      }
      dirty.add(node);
    }
  };
  const observer = new MutationObserver(collect);
  const stop = () => observer.disconnect();
  signal.addEventListener("abort", stop, { once: true });
  observer.observe(editor, {
    childList: true,
    subtree: true,
    characterData: true,
    attributes: true,
  });
  return () => {
    collect(observer.takeRecords());
    stop();
    signal.removeEventListener("abort", stop);
    if (dirty.has(editor)) {
      return false;
    }
    for (const root of renderedRoots.get(editor) ?? []) {
      if (dirty.has(root.element)) {
        root.key = undefined;
      }
    }
    return true;
  };
}

// Match the unchanged tail from the end. Adding a paragraph near the top
// should not replace every DOM node that follows it.
function alignRoots(editor: HTMLElement, keys: string[]) {
  const previous = renderedRoots.get(editor);
  if (!previous || previous.length === keys.length) {
    return previous;
  }
  let before = previous.length;
  let after = keys.length;
  while (before && after && previous[before - 1].key === keys[after - 1]) {
    before--;
    after--;
  }
  const aligned: (RenderedRoot | undefined)[] = previous.slice(
    0,
    Math.min(before, after),
  );
  for (let index = after; index < before; index++) {
    const { element } = previous[index];
    if (element.parentNode === editor) {
      element.remove();
    }
  }
  // Empty slots are insertions before the next retained root.
  aligned.length = after;
  for (let index = before; index < previous.length; index++) {
    aligned.push(previous[index]);
  }
  return aligned;
}

function reindexRoot(root: RenderedRoot, firstIndex: number) {
  const shift = firstIndex - root.firstIndex;
  if (!shift) {
    return root;
  }
  return {
    ...root,
    firstIndex,
    nextIndex: root.nextIndex + shift,
    leaves: root.leaves.map((leaf) => ({ ...leaf, index: leaf.index + shift })),
  };
}

export function renderedBlock(editor: HTMLElement, index: number) {
  const root = renderedRoots
    .get(editor)
    ?.find((item) => index >= item.firstIndex && index < item.nextIndex);
  return root?.elements[index - root.firstIndex];
}

/** Use the same preorder as renderedBlock, including non-editable list containers. */
export function renderedIndex(editor: HTMLElement, element: HTMLElement) {
  const root = renderedRoots
    .get(editor)
    ?.find((entry) => entry.element.contains(element));
  if (!root) {
    return undefined;
  }
  const local = root.elements.indexOf(element);
  if (local >= 0) {
    return root.firstIndex + local;
  }
  return undefined;
}

export function lastEditableLine(editor: HTMLElement, leaf: HTMLElement) {
  const last = renderedRoots.get(editor)?.at(-1)?.leaves.at(-1);
  return (
    last?.element === leaf ||
    !last ||
    last.element.getBoundingClientRect().top < leaf.getBoundingClientRect().bottom
  );
}

export function rootAtHeight(editor: HTMLElement, clientY: number) {
  const index = blockAtHeight(editor, clientY);
  return renderedRoots.get(editor)?.find((root) => root.firstIndex === index);
}

// Split the gap between adjacent roots at its midpoint.
export function blockAtHeight(editor: HTMLElement, clientY: number) {
  const roots = renderedRoots.get(editor) ?? [];
  let previous: { index: number; bottom: number } | undefined;
  for (const root of roots) {
    if (!(root.element instanceof Element)) {
      continue;
    }
    const { top, bottom } = root.element.getBoundingClientRect();
    if (previous && clientY < (previous.bottom + top) / 2) {
      return previous.index;
    }
    if (clientY <= bottom) {
      return root.firstIndex;
    }
    previous = { index: root.firstIndex, bottom };
  }
  return previous?.index;
}

function highlightBlocks(
  roots: RenderedRoot[],
  selected: boolean,
  anchor: number,
  focus: number,
) {
  const first = Math.min(anchor, focus);
  const last = Math.max(anchor, focus);
  for (const root of roots) {
    if (root.element instanceof HTMLElement) {
      root.element.toggleAttribute(
        "data-block-selected",
        selected && first <= root.firstIndex && root.firstIndex <= last,
      );
    }
  }
}

export type ReadSelection = ReturnType<typeof renderEditableDocument>;

function selectionDirection([anchor, start, focus, end]: DocumentSelection) {
  return {
    backward: anchor > focus || (anchor === focus && start > end),
    collapsed: anchor === focus && start === end,
  };
}

/** Coordinates refer to this render only. A browser mutation never becomes an editor document. */
export function renderEditableDocument(
  editor: HTMLElement,
  nodes: MarkdownNode[],
  coordinates: DocumentSelection,
  reuse = false,
  { renderExtension, renderInline, renderImage }: Omit<RenderOptions, "showUrls"> = {},
) {
  const keys = nodes.map((node) => JSON.stringify(node));
  let previous: ReturnType<typeof alignRoots>;
  if (reuse) {
    previous = alignRoots(editor, keys);
  }
  const roots: RenderedRoot[] = [];
  const leaves: RenderedBlock[] = [];
  const blocks = new Map<Node, RenderedBlock>();
  const byIndex = new Map<number, RenderedBlock>();
  let nextIndex = 0;
  let elements: HTMLElement[] = [];
  const visit = (node: MarkdownNode, element: Node): HTMLElement => {
    if (!(element instanceof HTMLElement)) {
      throw new Error("Missing rendered block");
    }
    const index = nextIndex++;
    const local = elements.length;
    elements.push(element);
    if (
      node.kind === "extensionBlock" ||
      (["quote", "ordered", "bullet", "item"].includes(node.kind) &&
        node.children.length)
    ) {
      const children = node.children.map((child, childIndex) =>
        visit(child, element.children[childIndex]),
      );
      if (node.kind !== "extensionBlock") {
        return element;
      }
      const rendered = renderExtension?.(node, children) ?? element;
      elements[local] = rendered;
      markExtension(rendered, node);
      if (rendered !== element) {
        element.replaceWith(rendered);
      }
      if (!children.length) {
        rendered.contentEditable = "false";
        leaves.push(prepareBlock(node, rendered, index));
      }
      return rendered;
    }
    const block = prepareBlock(node, element, index);
    leaves.push(block);
    return element;
  };
  if (!previous) {
    editor.replaceChildren();
  }
  let current = editor.firstChild;
  nodes.forEach((node, index) => {
    const key = keys[index];
    const old = previous?.[index];
    if (old?.key === key && old.element === current) {
      const retained = reindexRoot(old, nextIndex);
      roots.push(retained);
      nextIndex = retained.nextIndex;
      for (const leaf of retained.leaves) {
        leaves.push(leaf);
      }
      current = current.nextSibling;
      return;
    }

    const element = renderNode(node, { renderInline, renderImage });
    const firstIndex = nextIndex;
    const firstLeaf = leaves.length;
    if (current && old) {
      const next = current.nextSibling;
      editor.replaceChild(element, current);
      current = next;
    } else {
      editor.insertBefore(element, current);
    }
    elements = [];
    const root = visit(node, element);
    roots.push({
      elements,
      key,
      element: root,
      firstIndex,
      nextIndex,
      leaves: leaves.slice(firstLeaf),
    });
  });
  while (current) {
    const next = current.nextSibling;
    editor.removeChild(current);
    current = next;
  }
  for (const block of leaves) {
    blocks.set(block.element, block);
    byIndex.set(block.index, block);
  }
  renderedRoots.set(editor, roots);
  const blockAt = (index: number) => {
    const block = byIndex.get(index);
    if (!block) {
      throw new Error("Invalid selection block");
    }
    return block;
  };
  const [anchor, start, focus, end, affinity] = coordinates;
  const selected = affinity === blockSelectionTag;
  const { backward, collapsed } = selectionDirection(coordinates);
  highlightBlocks(roots, selected, anchor, focus);
  const selectionPoint = (
    index: number,
    offset: number,
    upstream: boolean,
    after: boolean,
  ): Point => {
    if (!selected) {
      const block = blockAt(index);
      // Keep the caret's invisible landing spot outside a nonempty text range.
      const endOfText = after && !collapsed && offset === block.length;
      return caretPoint(block, offset, upstream || endOfText);
    }
    const root = roots.findIndex((item) => item.firstIndex === index);
    if (root < 0) {
      throw new Error("Invalid block selection");
    }
    return [editor, root + Number(after)];
  };
  const anchorPoint = selectionPoint(anchor, start, Boolean(affinity & 1), backward);
  const focusPoint = selectionPoint(focus, end, Boolean(affinity & 2), !backward);
  if (!editor.hidden && editor.isConnected) {
    document.getSelection()?.setBaseAndExtent(...anchorPoint, ...focusPoint);
  }

  const endpoint = (
    point: Node,
    offset: number,
    copy: boolean,
    endEdge: boolean,
  ): Endpoint | null => {
    if (!editor.contains(point)) {
      return null;
    }
    for (let ancestor: Node | null = point; ancestor; ancestor = ancestor.parentNode) {
      const block = blocks.get(ancestor);
      if (block && (copy || block.editable)) {
        let position = inlineOffset(block, point, offset);
        if (copy && !block.length && endEdge && offset > 0) {
          position = block.copyLength;
        }
        return [block.index, position, pointAffinity(point, offset)];
      }
    }
    // Selecting an entire element places the DOM endpoint on its parent.
    return outerEndpoint(leaves, point, offset, copy, endEdge);
  };
  return (
    selection: Selection | StaticRange | null,
    copy = false,
  ): DocumentSelection | null => {
    if (!selection) {
      return null;
    }
    const points = nativePoints(selection);
    if (!points.anchor || !points.focus) {
      return null;
    }
    // DOM cannot distinguish both affinities at every caret (e.g. at block end).
    if (
      samePoint(points.anchor, points.start, anchorPoint) &&
      samePoint(points.focus, points.end, focusPoint)
    ) {
      return coordinates;
    }
    const from = endpoint(points.anchor, points.start, copy, points.backward);
    const to = endpoint(
      points.focus,
      points.end,
      copy,
      !points.backward &&
        !samePoint(points.anchor, points.start, [points.focus, points.end]),
    );
    if (!from || !to) {
      return null;
    }
    return [from[0], from[1], to[0], to[1], from[2] | (to[2] << 1)];
  };
}
