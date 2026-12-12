# Implementation proofs

Run from the repository root with Rust 1.100.1, Verus 0.2026.12.06.d8ac11a and Node 24.
[CI](../.github/workflows/verify.yml) pins the Linux archive and its checksum.

```sh
rustup target add wasm32-unknown-unknown
verus --no-cheating --crate-type lib verification/check.rs
cargo test --locked --workspace
cargo build --locked --profile wasm-release --target wasm32-unknown-unknown -p stratalith-wasm
cargo test --locked -p stratalith-markdown --test common_mark wasm_commonmark -- --ignored --exact
```

[check.rs](check.rs) imports production modules by path. Verus reads the contracts
guarded by `verus_keep_ghost`. Cargo compiles the same function bodies without
the annotations or any Verus dependency. Keep executable logic unconditional.

## What the proofs establish

| Production code | Proven properties and preconditions |
| --- | --- |
| [Node arena](../crates/stratalith-core/src/document/arena.rs) | Lookup checks slot and generation. Insertion creates a fresh live ID. Removal invalidates the ID. Other lookups are preserved. Restoring a snapshot raises the allocation generation without changing live nodes. The [free-list proof](../crates/stratalith-core/src/document/free_list.rs) preserves a finite, duplicate-free chain of vacant slots under allocation and release. Requires accurate counts and available generation space. |
| [Node types](../crates/stratalith-core/src/kind.rs) and [insertion](../crates/stratalith-core/src/document/insert.rs) | Allowed parent-child pairs, exact root or child insertion, ancestor check for nested links with an image boundary, and unchanged state on rejection. The [tree proof](../crates/stratalith-core/src/document/integrity.rs) establishes the empty tree and preserves parent links, uniqueness, allowed edges and acyclicity through root and child insertion, given allocation space. |
| [Subtree removal](../crates/stratalith-core/src/document/remove.rs) | Removes exactly the IDs visited from the selected node, preserves unrelated lookups and unlinks the node from its sibling list. Requires a finite traversal without repeated nodes and a parent outside the subtree. |
| [Position resolution](../crates/stratalith-core/src/position.rs) and [inline traversal](../crates/stratalith-core/src/document/resolve.rs) | For both affinities, accepts precisely the offsets from zero through the scalar length of a text block. Checks the node and local offset against a recursive traversal. Covers empty leaves, opaque images, code blocks, missing IDs and non-text blocks. Requires live inline links traversable within the arena node count and a representable length. |
| [Selections](../crates/stratalith-core/src/selection.rs) | Both endpoints are validated. Ranges follow preorder, breaking ties in favor of the anchor. Assumes traversable blocks and a valid preorder path to the first of two distinct valid blocks. |
| [Coordinates](../crates/stratalith-core/src/coordinates.rs) | Insert/delete and split/join offset round trips, boundary selection and exact intersection of a deletion with a leaf. |
| [Change sets](../crates/stratalith-core/src/remap.rs) and [induction](trace.rs) | For every finite sequence of the five change variants, a valid cursor remains on a live block at an in-bounds offset with unchanged affinity, provided the block lengths evolve according to each change. |
| [History](../crates/stratalith-core/src/history.rs) | Stack updates for merged and separate records, redo invalidation, no-op on an empty stack, and undo/redo restoring the swapped data and both stacks. Selection comes from the stored endpoints. Snapshot generation preparation and the decision to merge are separate. |
| [Block markers](../crates/stratalith-markdown/src/parser/blocks/markers.rs) and [emphasis](../crates/stratalith-markdown/src/parser/inlines/delimiters.rs) | Maximal marker runs, ATX prefixes, thematic breaks, bullet and decimal list markers, fence conditions, flanking given neighbor classes, the rule of three, nearest compatible opener and delimiter consumption. Callers supply the line context and Unicode classifications. |
| [Fence emission](../crates/stratalith-markdown/src/serialize/fence.rs) | The selected width is the smallest allowed width longer than every marker run in the body. |
| [WASM positions](../crates/stratalith-wasm/src/utf16.rs) | Counting UTF-16 units and looking up byte boundaries are inverse on scalar boundaries. A missing boundary returns None. The caller provides UTF-8 bytes from Rust strings. [Patch bounds](../crates/stratalith-wasm/src/patch.rs) preserve scalar boundaries and reconstruct the new byte sequence exactly. |

The Verus total includes loop and termination obligations and generated methods.
It is not a percentage of the editor covered by proofs.

## Remaining trust boundaries

The proofs do not yet show that every tree mutation preserves the global tree
and arena invariants, or that every editor command emits the modeled block
length transitions. Parsing, serialization, input decoding, UI events and the
entire undo/redo command path are only partially covered. CommonMark has a
natural-language specification. The formalized rules require independent
review. The existing parser rejects nesting above 128 levels.

Rust compilation, allocation, the WASM runtime and the host remain trusted.
The final test above needs a built WASM module. It runs the Node editing checks,
compares native and WASM tree encodings and canonical output on all 652
CommonMark 0.31.2 examples, then reparses the canonical output in WASM. Native
tests independently check the reference HTML. [Cursor tests](../crates/stratalith-markdown/tests/support/cursors.rs)
exercise nine commands at every caret position in these examples, with both
affinities, undo and redo. These are finite tests.
