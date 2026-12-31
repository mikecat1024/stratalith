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
