import { buttonById, elementById } from "./elements.js";
import { local } from "./language.js";

const states = {
  loading: () =>
    local("Preparing offline access…", "オフラインで開く準備をしています…"),
  ready: () =>
    local(
      "You can open and edit notes offline.",
      "オフラインでもノートを開いて編集できます。",
    ),
  update: () =>
    local(
      "Offline access is ready. Close all Stratalith tabs to finish updating.",
      "オフラインで使えます。すべてのタブでStratalithを閉じると、次回から最新版に切り替わります。",
    ),
  unavailable: () =>
    local(
      "This browser can’t reopen notes offline here.",
      "この環境でノートを開き直すには接続が必要です。",
    ),
  error: () =>
    local(
      "Couldn’t prepare offline access.",
      "オフラインで開く準備ができませんでした。",
    ),
};

function show(state: keyof typeof states) {
  const section = elementById("offline");
  section.dataset.state = state;
  elementById("offline-state").textContent = states[state]();
  buttonById("offline-retry").hidden = state !== "error";
  section.hidden = false;
}

function observe(registration: ServiceWorkerRegistration) {
  const watch = () => {
    const worker =
      registration.installing ?? registration.waiting ?? registration.active;
    if (!worker) {
      show("error");
      return;
    }
    const update = () => {
      if (worker.state === "activated") {
        show("ready");
      } else if (registration.active?.state === "activated") {
        if (worker.state === "installed") {
          show("update");
        } else {
          show("ready");
        }
      } else if (worker.state === "redundant") {
        show("error");
      }
    };
    worker.addEventListener("statechange", update);
    update();
  };
  registration.addEventListener("updatefound", watch);
  watch();
}

async function prepare() {
  show("loading");
  try {
    const worker = new URL("./offline-worker.js", location.href);
    const registration = await navigator.serviceWorker.register(worker, {
      updateViaCache: "none",
    });
    observe(registration);
  } catch {
    show("error");
  }
}

export function setupOffline() {
  if (!window.isSecureContext || !("serviceWorker" in navigator)) {
    show("unavailable");
    return;
  }
  buttonById("offline-retry").addEventListener("click", () => void prepare());
  void prepare();
}
