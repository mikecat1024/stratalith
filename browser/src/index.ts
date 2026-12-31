import { type Presentation, bindEditor } from "./editor.js";
import { loadMarkdown } from "./wasm.js";

export {
  type BlockReplacement,
  type DocumentSelection,
  type DraftCapture,
  EditCommand,
  type Markdown,
  type MarkdownNode,
  blockSelectionTag,
  loadMarkdown,
  versionNodes,
} from "./wasm.js";
export type { Presentation } from "./editor.js";
export { markExtension, renderDocument } from "./rich-text.js";
export type { RenderExtensionBlock, RenderExtensionInline } from "./rich-text.js";

interface EditorOptions extends Presentation {
  wasmUrl: string | URL;
  onError?: (error: unknown) => void;
}

const mounted = new WeakSet<HTMLElement>();

function reserve(element: HTMLElement) {
  if (mounted.has(element)) {
    throw new Error("An editor is already mounted on this element");
  }
  mounted.add(element);
}

function attachReserved(...args: Parameters<typeof bindEditor>) {
  const editor = bindEditor(...args);
  let active = true;
  return {
    ...editor,
    destroy(this: void) {
      if (active) {
        active = false;
        editor.destroy();
        mounted.delete(args[0]);
      }
    },
  };
}

/** Attach an initialized document, including any draft restored before mounting. */
export function attachEditor(...args: Parameters<typeof bindEditor>) {
  reserve(args[0]);
  try {
    return attachReserved(...args);
  } catch (error) {
    mounted.delete(args[0]);
    throw error;
  }
}

/** Mount an empty Markdown editor. Destroy it before reusing the same element. */
export async function mountEditor(element: HTMLElement, options: EditorOptions) {
  reserve(element);
  try {
    const markdown = await loadMarkdown(options.wasmUrl);
    const editor = attachReserved(
      element,
      markdown,
      options.onError ?? reportError,
      options,
    );
    return {
      toMarkdown: markdown.toMarkdown,
      sharing: editor.sharing,
      destroy: editor.destroy,
    };
  } catch (error) {
    mounted.delete(element);
    throw error;
  }
}
