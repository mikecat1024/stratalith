// build.sh prepends the bundle version and integrity of every runtime asset.
declare const self: ServiceWorkerGlobalScope;
declare const version: string;
declare const entries: [string, string][];

const scope = self.registration.scope;
const prefix = "stratalith:assets:" + encodeURIComponent(scope) + ":";
const cacheName = prefix + version;
const index = new URL("index.html", scope).href;
const files = new Map(
  entries.map(([path, digest]) => [new URL(path, scope).href, digest]),
);

async function install() {
  const cache = await caches.open(cacheName);
  const requests = Array.from(
    files,
    ([url, integrity]) =>
      new Request(url, {
        integrity,
        mode: "same-origin",
        credentials: "omit",
        redirect: "error",
        cache: "reload",
      }),
  );
  // Publish the set atomically. A partial deployment must leave the old editor usable.
  await cache.addAll(requests);
}

async function activate() {
  const keys = await caches.keys();
  const old = keys.filter((key) => key.startsWith(prefix) && key !== cacheName);
  await Promise.all(old.map((key) => caches.delete(key)));
  await self.clients.claim();
}

async function serve(request: Request, key: string) {
  try {
    const cached = await caches.match(key, { cacheName });
    if (cached) {
      return cached;
    }
  } catch {
    // Storage can become unavailable while an editor tab is open.
  }
  return fetch(request);
}

// Do not switch builds while someone is writing in a tab using the old one.
self.addEventListener("install", (event) => event.waitUntil(install()));
self.addEventListener("activate", (event) => event.waitUntil(activate()));
self.addEventListener("fetch", (event) => {
  const { request } = event;
  if (request.method !== "GET" || request.headers.has("Range")) {
    return;
  }
  let key = request.url;
  if (request.mode === "navigate" && key === scope) {
    key = index;
  }
  if (files.has(key)) {
    event.respondWith(serve(request, key));
  }
});
