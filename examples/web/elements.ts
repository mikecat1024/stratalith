export function elementById(id: string) {
  const element = document.getElementById(id);
  if (!element) {
    throw new Error(`Missing #${id}`);
  }
  return element;
}

export function buttonById(id: string) {
  const button = elementById(id);
  if (!(button instanceof HTMLButtonElement)) {
    throw new Error(`Expected a button for #${id}`);
  }
  return button;
}

export function dialogById(id: string) {
  const dialog = elementById(id);
  if (!(dialog instanceof HTMLDialogElement)) {
    throw new Error(`Expected a dialog for #${id}`);
  }
  return dialog;
}

export function visibleArea() {
  const area = window.visualViewport ?? {
    offsetLeft: 0,
    offsetTop: 0,
    width: innerWidth,
    height: innerHeight,
  };
  const header = document.querySelector("header");
  const { offsetLeft: left, offsetTop: top } = area;
  return {
    top: Math.max(top, header?.getBoundingClientRect().bottom ?? 0),
    bottom: top + area.height,
    left,
    right: left + area.width,
  };
}

export function keepEditorFocus(control: HTMLElement, signal?: AbortSignal) {
  // Cancel only mouse focus. Cancelling pointerdown can swallow the tap in WebKit.
  control.addEventListener("mousedown", (event) => event.preventDefault(), { signal });
}
