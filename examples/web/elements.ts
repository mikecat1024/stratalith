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
