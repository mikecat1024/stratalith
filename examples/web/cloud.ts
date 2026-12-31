import type { CloudAccount } from "./cloud-relay.js";
import { buttonById, elementById } from "./elements.js";
import { decode, encode, seal, unseal, vaultKey } from "./vault.js";
import { newId } from "./workspace.js";

async function request(path: string, init?: RequestInit): Promise<unknown> {
  const response = await fetch("/api/" + path, init);
  if (!response.ok) {
    throw new Error("Sync unavailable. Your local notes are still available.");
  }
  const data: unknown = await response.json();
  return data;
}

function fieldOf(data: unknown, key: string): string {
  if (data && typeof data === "object") {
    const value: unknown = Reflect.get(data, key);
    if (typeof value === "string") {
      return value;
    }
  }
  throw new Error("Invalid account response");
}
function noteEntry(value: unknown) {
  const id = fieldOf(value, "id");
  if (!/^[a-f0-9]{32}$/.test(id)) {
    throw new Error("Invalid note");
  }
  return { id, label: fieldOf(value, "label") };
}
export function cloudPanel(
  current: () => { id: string; connected: boolean },
  open: (local: string) => Promise<void>,
  toggle: (account: CloudAccount, remote: string) => void,
) {
  const button = buttonById("cloud");
  const dialog = elementById("cloud-dialog");
  if (!(dialog instanceof HTMLDialogElement)) {
    throw new Error("Missing account dialog");
  }
  button.hidden = false;
  const body = elementById("cloud-body");
  const message = elementById("cloud-message");
  let unlocked: CloudAccount | undefined;
  let nickname = "";
  const fail = (error: unknown) => {
    message.textContent = String(error);
  };
  const action = (text: string, run: () => Promise<void> | void) => {
    const control = document.createElement("button");
    control.type = "button";
    control.textContent = text;
    control.addEventListener("click", () => {
      body.inert = true;
      message.textContent = "";
      void Promise.resolve()
        .then(run)
        .catch(fail)
        .finally(() => {
          body.inert = false;
        });
    });
    body.append(control);
  };
  const addForm = (path: string, label: string) => {
    const form = document.createElement("form");
    form.method = "post";
    form.action = "/api/" + path;
    const submit = document.createElement("button");
    submit.textContent = label;
    form.append(submit);
    body.append(form);
  };
  const input = (placeholder: string) => {
    const field = document.createElement("input");
    field.autocomplete = "off";
    field.placeholder = placeholder;
    field.setAttribute("aria-label", placeholder);
    body.append(field);
    return field;
  };
  const showNotes = async (account: CloudAccount) => {
    const list = await request("notes?account=" + account.id);
    if (!Array.isArray(list)) {
      throw new Error("Invalid catalog");
    }
    const entries = list.map(noteEntry);
    const labels = await Promise.all(
      entries.map((entry) =>
        unseal(account.key, account.id + "/" + entry.id + "/title", entry.label),
      ),
    );
    body.replaceChildren(
      "Signed in as " +
        nickname +
        ". Synced notes and their history stay on this browser after sign-out.",
    );
    const prefix = "stratalith-cloud:" + account.id + ":";
    const local = current();
    const linked = localStorage.getItem(prefix + local.id);
    const bind = (id: string, remote: string) => {
      if (current().id !== id) {
        throw new Error("Note changed. Try again.");
      }
      localStorage.setItem(prefix + id, remote);
      localStorage.setItem(prefix + "remote:" + remote, id);
      toggle(account, remote);
      dialog.close();
    };
    if (local.connected) {
      action("Pause sync for this note", () => {
        toggle(account, "");
        dialog.close();
      });
    } else if (linked) {
      action("Resume sync for this note", () => bind(local.id, linked));
    } else {
      action("Sync this note including deleted text and history", () => {
        bind(local.id, newId());
      });
    }
    body.append("Cloud notes");
    for (const [index, entry] of entries.entries()) {
      action(labels[index] || "Untitled", async () => {
        const id = localStorage.getItem(prefix + "remote:" + entry.id) ?? newId();
        await open(id);
        if (current().id !== id) {
          throw new Error("Cannot open note");
        }
        if (!current().connected) {
          bind(id, entry.id);
        }
        dialog.close();
      });
    }
    addForm("link", "Link another Google login (within 5 min of sign-in)");
    addForm("logout", "Sign out");
  };

  const show = async () => {
    body.replaceChildren();
    message.textContent = "Checking account…";
    const response = await fetch("/api/session");
    message.textContent = "";
    if (response.status === 401) {
      addForm("login", "Continue with Google");
      return;
    }
    if (!response.ok) {
      throw new Error("Private sync is unavailable.");
    }
    const id = fieldOf(await response.json(), "account");
    if (unlocked && unlocked.id !== id) {
      throw new Error("Account changed. Reload to continue.");
    }
    if (unlocked) {
      await showNotes(unlocked);
      return;
    }

    const path = "profile?account=" + id;
    const profile = await request(path);
    const unlock = async (secret: string, envelope: string) => {
      const bytes = decode(secret.trim());
      if (bytes.length !== 32) {
        throw new Error("Invalid sync key");
      }
      const key = await vaultKey(bytes);
      nickname = await unseal(key, id + "/profile", envelope);
      unlocked = { id, key };
      await showNotes(unlocked);
    };
    if (!profile || typeof profile !== "object") {
      throw new Error("Invalid profile");
    }
    const storedEnvelope = "name" in profile && fieldOf(profile, "name");
    if (storedEnvelope) {
      const field = input("Sync key");
      field.type = "password";
      action("Unlock notes", async () => unlock(field.value, storedEnvelope));
    } else {
      body.append(
        "Save this sync key in a password manager. You need it on every sign-in. Lost keys cannot be recovered.",
      );
      const field = input("Your new sync key");
      field.value = encode(crypto.getRandomValues(new Uint8Array(32)));
      field.readOnly = true;
      const name = input("Nickname");
      name.maxLength = 48;
      action("I saved my key · Create notebook", async () => {
        if (!name.value.trim()) {
          throw new Error("Choose a nickname");
        }
        const key = await vaultKey(decode(field.value));
        const envelope = await seal(key, id + "/profile", name.value.trim());
        const saved = await request(path, {
          method: "POST",
          headers: { "X-Profile": envelope },
        });
        await unlock(field.value, fieldOf(saved, "name"));
      });
    }
    addForm("logout", "Sign out");
  };
  dialog.addEventListener("close", () => body.replaceChildren());
  button.addEventListener("click", () => {
    dialog.showModal();
    void show().catch(fail);
  });
}
