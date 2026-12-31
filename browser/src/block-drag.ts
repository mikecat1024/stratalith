import { blockAtHeight } from "./rich-text.js";

function inGutter(editor: HTMLElement, event: PointerEvent) {
  if (
    event.target !== editor ||
    event.pointerType === "touch" ||
    event.button !== 0 ||
    !event.isPrimary
  ) {
    return false;
  }
  const style = getComputedStyle(editor);
  const rect = editor.getBoundingClientRect();
  return (
    event.clientX < rect.left + parseFloat(style.paddingLeft) ||
    event.clientX > rect.right - parseFloat(style.paddingRight)
  );
}

export function scrollAtEdge(clientY: number) {
  const delta = Math.min(0, clientY - 32) + Math.max(0, clientY - innerHeight + 32);
  if (!delta) {
    return false;
  }
  const before = window.scrollY;
  window.scrollBy(0, Math.max(-20, Math.min(20, delta)));
  return before !== window.scrollY;
}

export function bindBlockDrag(
  editor: HTMLElement,
  signal: AbortSignal,
  select: (anchor: number, focus: number) => void,
) {
  let drag:
    | {
        id: number;
        anchor: number;
        focus?: number;
        startX: number;
        startY: number;
        y: number;
      }
    | undefined;
  let frame = 0;
  const stop = () => {
    cancelAnimationFrame(frame);
    frame = 0;
    drag = undefined;
  };
  const update = () => {
    frame = 0;
    if (!drag) {
      return;
    }
    const { y, anchor } = drag;
    const focus = blockAtHeight(editor, y);
    if (focus !== undefined && focus !== drag.focus) {
      drag.focus = focus;
      select(anchor, focus);
    }
    if (scrollAtEdge(y)) {
      frame = requestAnimationFrame(update);
    }
  };
  const down = (event: PointerEvent) => {
    if (!inGutter(editor, event)) {
      return;
    }
    const anchor = blockAtHeight(editor, event.clientY);
    if (anchor !== undefined) {
      event.preventDefault();
      editor.focus({ preventScroll: true });
      editor.setPointerCapture(event.pointerId);
      drag = {
        id: event.pointerId,
        anchor,
        startX: event.clientX,
        startY: event.clientY,
        y: event.clientY,
      };
    }
  };
  const move = (event: PointerEvent) => {
    if (drag?.id !== event.pointerId) {
      return;
    }
    drag.y = event.clientY;
    if (
      !frame &&
      (drag.focus !== undefined ||
        Math.hypot(event.clientX - drag.startX, drag.y - drag.startY) >= 4)
    ) {
      update();
    }
  };
  const end = (event: PointerEvent) => {
    if (drag?.id === event.pointerId) {
      stop();
    }
  };
  editor.addEventListener("pointerdown", down, { signal });
  editor.addEventListener("pointermove", move, { signal });
  editor.addEventListener("lostpointercapture", end, { signal });
  editor.addEventListener("pointerup", end, { signal });
  editor.addEventListener("pointercancel", end, { signal });
  window.addEventListener("blur", stop, { signal });
  signal.addEventListener("abort", stop, { once: true });
}
