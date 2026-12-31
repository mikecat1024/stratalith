import { buttonById, dialogById, elementById } from "./elements.js";
import { local, ui } from "./language.js";
import { localWorkspace, workspaceFor } from "./workspace.js";

function personalUrl(location: URL) {
  // The Docker demo redirects / to the shared workspace. Use the direct entry.
  const personal = new URL("./index.html", location);
  return personal.href;
}

function joined(url: string) {
  const previous: unknown = history.state;
  return (
    !!previous &&
    typeof previous === "object" &&
    "stratalithDemo" in previous &&
    previous.stratalithDemo === url
  );
}

function openPrompt(address?: string) {
  const prompt = dialogById("demo-dialog");
  if (address) {
    elementById("demo-host").textContent = new URL(address).host;
  } else {
    elementById("demo-heading").textContent = local(
      "Can’t open this demo",
      "共有デモを開けません",
    );
    elementById("demo-summary").textContent = local(
      "The server address is invalid. Check the link or open your personal notes.",
      "共有先のアドレスが正しくありません。リンクを確かめるか、自分のノートを開いてください。",
    );
    elementById("demo-server").hidden = true;
    elementById("demo-private").hidden = true;
    buttonById("demo-enter").hidden = true;
  }
  return new Promise<boolean>((resolve) => {
    prompt.addEventListener("close", () => resolve(prompt.returnValue === "enter"), {
      once: true,
    });
    prompt.showModal();
  });
}

function showNotice(personal: string) {
  elementById("demo-notice").hidden = false;
  elementById("demo-leave").setAttribute("href", personal);
  buttonById("device").removeAttribute("aria-haspopup");
  elementById("import-help").hidden = true;
  elementById("guide-links").hidden = true;
  elementById("device").querySelector("span")?.replaceChildren(ui("Shared demo"));
  elementById("storage-help").textContent = ui(
    "This demo shares edits and history with everyone on the relay. Keep private notes out of the demo.",
  );
  elementById("delete-description").textContent = ui(
    "This deletes the note and its history from this browser and stops syncing it. The shared copy stays on the server.",
  );
}

export async function chooseWorkspace(location: URL) {
  const workspace = workspaceFor(location);
  if (workspace?.kind === "local") {
    return workspace;
  }
  const personal = personalUrl(location);
  if (!workspace || !joined(workspace.relay)) {
    const accepted = await openPrompt(workspace?.relay);
    if (!workspace || !accepted) {
      history.replaceState(null, "", personal);
      return localWorkspace;
    }
    // Reloading this history entry keeps the session. A new link needs its own decision.
    history.replaceState({ stratalithDemo: workspace.relay }, "");
  }
  showNotice(personal);
  return workspace;
}
