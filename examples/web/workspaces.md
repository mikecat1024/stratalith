# Workspaces and account sync

## Current behavior

The public editor opens without an account. [workspace.ts](workspace.ts) resolves
each note to one IndexedDB draft. The same resolution applies to opening,
saving and deleting notes.

| Workspace | Catalog in localStorage | Draft ID used for IndexedDB storage | Sync |
| --- | --- | --- | --- |
| Local | `stratalith-notes:local` | Existing note ID | None |
| Shared demo | `stratalith-notes:<absolute relay URL>` | Catalog key followed by `:` and the note ID | Demo relay |

The local sample and the shared demo both use the ID `original`. The local
sample stays in this browser. The shared demo uses the fixed relay target
`stratalith-demo1`. Opening a demo link asks you to confirm the server
before the editor connects. Reloading the same history entry keeps your
choice. Anyone who can reach the demo relay can participate. Keep private
documents out of it.

[The catalog](catalog.ts) stores titles, pins and local Trash entries.
Moving a local note to Trash keeps its draft and named versions in IndexedDB.
Restoring it reuses its ID. A [backup](archive.ts) includes active local
notes and their histories. Importing a backup assigns a fresh ID to every
copy. In the demo, deleting a note removes its local draft and leaves the
relay copy intact.

The public editor caches its application files for offline use once the
service worker is ready. The cache contains no note data. Drafts, the
catalog and the application cache all depend on the browser profile and
site data. Keep a separate backup before changing profiles or clearing data.

## Optional Cloudflare build

The [Cloudflare example](../cloudflare) uses the local catalog and lets a
signed-in user sync selected notes. [cloud.ts](cloud.ts) stores account-specific
pairs of local and remote IDs under `stratalith-cloud:<account ID>:`.
It ignores demo relay links. The user unlocks the notebook with a separate
sync key and chooses which notes to resume after reloading. Signing out
leaves local copies readable in that browser profile. Moving a note to
Trash affects the local copy. Restore it before reopening its cloud copy.

## Proposed account model

The following design describes a future service with account-scoped
workspaces, automatic imports and team permissions. The per-note Cloudflare
example above implements a smaller set of features.

- Each installation assigns an immutable account ID to a signed-in user.
  A CRDT writer ID identifies an edit stream and grants no access.
- An account starts with a private personal workspace. Each document belongs
  to one workspace. Store its creator separately so removing a member
  leaves team documents intact.
- Scope browser catalogs, drafts and pending uploads by installation,
  account and workspace. Within that scope, key each document by its
  server ID. Changing a title or email address preserves these keys.
- Owners manage membership and deletion. Editors read and write. Viewers
  read. Deny access without membership. The server checks the session and
  current permissions before listing, subscribing or accepting writes.
  Revocation closes affected subscriptions and blocks queued uploads.
- Sync the document list as well as edits. A new device must find notes
  without knowing their IDs. Keep deletion markers so a stale device
  cannot recreate a deleted document on reconnect.

### Proposed first sign-in

1. Offer to sync this browser's local notes to the named personal workspace
   during sign-in. Explain that history includes deleted text. A user who
   declines can keep writing locally. Exclude every demo catalog.
2. Persist an import ID and the mapping of local note IDs to import items
   in IndexedDB before uploading. Serialize creation across tabs. Reserve a
   fresh document ID on the server for each item, including `original`.
   Enforce uniqueness on the destination workspace, import ID and item ID.
   A retry after a lost response must return the same document.
3. Transfer the saved operations and catch up with edits made during the
   transfer. Mark a note synced only after the server acknowledges the
   saved revision and its catalog entry. Keep the local draft recoverable
   on failure. Resume pending items only under the same account.
4. On sign-out, close subscriptions, cancel retries and clear the active
   account view. Keep account drafts separate from the guest catalog.
   Reopening the original guest workspace must never automatically send
   previously imported notes to another account.

For the first sharing feature, create a separate document from the visible
content. Replaying the private operation log to a new reader would also
disclose deleted text.

### Verification plan

First verify offline save, reopen and recovery for a single local document.
Next test personal sync across two devices, including interrupted import,
repeated sign-in and switching accounts. Add team access only after tests
cover revoked permissions, offline edits and deletion during disconnection.
