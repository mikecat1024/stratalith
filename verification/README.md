# Implementation proofs

The [integration goals](GOALS.md) prioritize the shared editor and lossless
Document Tree snapshots, followed by collaboration and platform equivalence,
then CommonMark I/O. The end-to-end theorem remains open. This inventory
records conditional results and the boundaries that still need proofs.

Run from the repository root with Rust 1.100.1, Verus 0.2026.12.06.d8ac11a and Node 24.
[CI](../.github/workflows/verify.yml) pins the Linux archive and its checksum.

```sh
rustup target add wasm32-unknown-unknown
verus --no-cheating --crate-type lib verification/check.rs
cargo test --locked --workspace
cargo build --locked --profile wasm-release --target wasm32-unknown-unknown -p stratalith-wasm
cargo test --locked -p stratalith-markdown --test common_mark wasm_commonmark -- --ignored --exact
node --wasm-max-mem-pages=256 verification/wasm.mjs --limited-memory
cargo build --locked --profile wasm-release --target wasm32-unknown-unknown -p stratalith-wasm --features sync
cargo test --locked -p stratalith-core --features sync --test wasm_projection -- --ignored --exact hidden_leaf_delivery
```

[check.rs](check.rs) imports production modules by path. Verus reads the contracts
guarded by `verus_keep_ghost`. Cargo compiles the same function bodies without
the annotations or any Verus dependency. Keep executable logic unconditional.

## What the proofs establish

| Production code | Proven properties and preconditions |
| --- | --- |
| [Node IDs](../crates/stratalith-document/src/document/id.rs) | A successful allocation returns the previous counter and advances it by one. At `u64::MAX` the allocator returns `None` and leaves the counter unchanged. The last issuable ID is `u64::MAX - 1`. |
| [Arena storage](../crates/stratalith-document/src/document/store.rs) | Every live key is below the next ID. Lookup, mutable borrowing, insertion and removal preserve this invariant. Supplied insertion succeeds exactly for an absent key at or below the counter and below `u64::MAX`. Restoring an older key consumes no ID, even at exhaustion. Callers enforce [identity across revisions](#node-identity-across-revisions). |
| [Public transaction API](../crates/stratalith-document/src/transaction/dispatch.rs) | [Construction](construction.rs) preserves the exact edit sequence for vectors and fixed-size arrays. The production `stage` and `apply` methods check IDs and dispatch the verified [classes of edits](#public-transaction-api). The public [node preview](#previewing-node-edits) checks the entire batch before dispatch. |
| [First text child](leaf_run.rs) | With a fresh ID and sufficient width, [insertion in a childless paragraph or heading](#first-text-child-in-a-nested-block) preserves existing content and order, produces one change and a complete plain insertion step, and maps any valid observer span. |
| [Ordinary transactions](retirement.rs) | On a sound document, any batch containing an insertion of a previously issued ID already absent from the starting revision fails in preview and application. This includes all descendants of a removed subtree under the measurement preconditions. The document, allocator and optional selection remain unchanged. |
| [Public projection API](../crates/stratalith-document/src/transaction/projection.rs) | [Seeding](../crates/stratalith-document/src/document/seed_ids.rs) establishes a one-to-one correspondence with the live IDs. [Reservations](reserved_ids.rs) preserve all previous assignments and bind every insertion to its key. Reopening a tree cannot grant a new projection permission to restore a missing older ID. See the [write conditions](#node-identity-across-revisions). |
| [Local IDs and shared keys](#local-ids-and-shared-keys) | [Registration](binding_trace.rs) preserves inverse lookups after every prefix, including duplicate and conflicting requests. With a valid map and sound document, [projection](../crates/stratalith-core/src/collaboration/tree/binding_projection.rs) succeeds exactly when the map covers all live nodes. The new projection contains exactly their assignments. |
| [Structural batches](structural_batch.rs) | Given a sound forest with [width headroom](structural_width.rs), the production staging loop handles any finite sequence of node insertions, subtree removals and whole-field text replacements. Each successful step preserves the forest and records the specified tree transition. Inside staging, the first failing edit discards the batch. [Allocator progress](assigned_prefix.rs) agrees with successful reservations even when some IDs are restored. The proof covers preview and both tracked and untracked application. |
| [Selections across structural transactions](structural_run.rs) | Given the same width bound over all proposed edits and an initially valid selection, every prefix preserves tree soundness and resolves both endpoints. Between any two prefixes the concatenated successful records carry every valid position to a valid position with the same affinity. An issued ID absent at one ordinary transaction boundary stays absent at later boundaries. See the [scope and failure cases](#positions-across-structural-transactions). |
| [Node registration](../crates/stratalith-document/src/document/node.rs) | Fresh allocation and supplied-ID registration preserve equality of every map key with its node ID. Fresh nodes have the requested parent and kind and no children. At exhaustion, fresh node, root, child and copy allocation return `None` with the arena and any root list unchanged. See [Node ID exhaustion](#node-id-exhaustion). |
| [Forest structure](forest.rs) | The empty arena and root list satisfy the forest invariant. Insertion requires a valid forest, an in-range index and a live parent for a child. The fresh root, child and copy proofs assume one available ID. The supplied-ID proof handles all counter and ID values, preserving the arena and roots on rejection. Roots are exactly the parentless nodes. Root and sibling lists are duplicate-free. Each parent link agrees with child membership in both directions. A strictly increasing rank on every parent-to-child edge rules out cycles. |
| [Quote and list wrapping](../crates/stratalith-document/src/document/wrap.rs) | On a sound document, `wrap_block` checks the source paragraph or heading, then the available IDs, then any existing-list target. It needs two IDs for a new list and one for a quote or a new item in an existing list. Every error leaves the document unchanged. Success consumes exactly those IDs, preserves all prior IDs and kinds, and changes only the wrapped block’s parent among existing nodes. The block becomes the sole child of a quote or list item. A new list has the requested kind and is tight. |
| [Transaction initialization](../crates/stratalith-document/src/document/tree.rs) | For an indexed forest with matching roots and valid placements, the production staging constructor uses the derived Clone implementation. The copy preserves root order, the next ID, the exact set of live keys and every node’s ID, parent, kind and ordered child IDs. All original in-bounds positions remain in bounds. Both the change log and deferred removal buffer start empty. |
| [Selection validation](../crates/stratalith-document/src/document/validation.rs) | On a sound document where each referenced text block has a cursor width representable by `usize`, `BlockSpan::validate` succeeds exactly when both endpoints refer to live text blocks and their offsets are within the inclusive bounds. The scan may stop at the requested offset. A failed check reports the first invalid endpoint (anchor before focus), distinguishing a missing node, a non-text block and an excessive offset with the exact block length. |
| [Selection order](../crates/stratalith-document/src/document/selection.rs) | On the same domain, `ordered_endpoints` rejects exactly the invalid spans. It compares scalar offsets within a block and uses the [unique preorder](preorder.rs) across blocks. Ties keep the anchor first, including opposite affinities. |
| [Block and node positions](../crates/stratalith-document/src/document/resolve.rs) | Under the same document and width conditions, `to_node_position` accepts exactly the in-bounds positions, with the same errors as validation. The first eligible leaf depends on affinity, including at zero-width sites. [Calling both directions](resolve_pair.rs) recovers the original block and offset by adding the local offset to the node start. |
| [Borrowed text blocks](../crates/stratalith-document/src/document/text_block.rs) | On an indexed arena, `TextBlock::new` accepts exactly live paragraphs, headings and code blocks. A missing ID gives `NodeNotFound` and any other kind gives `NotTextBlock`. On success, `node()` returns the requested node. On a sound document with subtree width fitting `usize`, `cursor_len` returns that width. |
| [Scalar ID ranges](../crates/stratalith-replica/src/text/replica.rs) | On a ready replica, `visible_range_of` returns a one-unit range for each visible scalar, the exact empty range for a hidden scalar, and `None` for an unknown ID. The [production scan](../crates/stratalith-replica/src/text/range_lookup.rs) uses the cached traversal and at most two run-map lookups. |
| [Local anchor addresses](../crates/stratalith-core/src/collaboration/tree/anchors/side.rs) | Given a valid position, a valid `NodeMap` covering the tree and an unchanged, correctly indexed replica of matching visible width, the [local composition](anchor_pair.rs) recovers both local IDs and the original position and affinity. [Capture](../crates/stratalith-core/src/collaboration/tree/anchors/capture.rs) identifies the shared keys and target. [Direct resolution](../crates/stratalith-core/src/collaboration/tree/anchors/direct.rs) returns the specified block and offset for a target satisfying `located`. See [conditions and limits](#from-block-positions-to-local-anchors). |
| [Code block deletion](../crates/stratalith-document/src/document/typing.rs) | On a sound document, `delete_code` validates the anchor before the focus and orders same-block endpoints by scalar offset. A nonempty deletion preserves the prefix and suffix, language, tree and next ID, and appends one matching `Change::Delete`. All valid cursors map to valid positions with the same block and affinity. Equal offsets and invalid ranges leave the document and log unchanged. Cross-block and non-code cases fall back unchanged. The production `Staged::apply` calls the helper for `Delete`. The width and success predictions include deletions. For code batches including whole-field replacement, the predictions also cover exact text and ordered logs across transactions. |
| [Direct text insertion](../crates/stratalith-document/src/document/typing.rs) | On a sound document, `insert_direct` splices the input at the Unicode scalar offset, preserves the language and tree, and appends exactly one matching insert record for nonempty input. Empty input at a valid offset is a no-op. Invalid offsets fail without mutation. The resulting scalar width fits in `usize` because it is bounded by the UTF-8 byte length. The new records map every valid cursor to a valid cursor in the same block with the same affinity. The verified dispatch accepts `InsertText` in code blocks and in paragraphs or headings with exactly one direct `Text` or inline `Code` child. At the downstream end of inline code the helper returns control without mutation so the existing handler can create a plain text sibling. The child starts at offset zero and accounts for the full block width. The edit retains the child ID and the complete parent node, including the heading level. Only code blocks accept `InsertHardBreak` here, inserting one LF. Other cases leave the document and log untouched for fallback handling. |
| [Plain text batches](plain.rs) | For insertions into code blocks or paragraphs and headings with a single text or inline code child, including hard breaks in code blocks, the initial tree and inputs determine the exact final Unicode scalar sequence for every such block. Successful batches preserve the heading level, code language and text node ID. |
| [Transaction application](../crates/stratalith-document/src/document/tree.rs) | The production `Document::apply_edits` used by `Transaction::apply` covers the following cases on a sound document. [Structural batches](#positions-across-structural-transactions) and batches of direct text insertions, replacements and quote/list wraps use staging with optional selection tracking. A lone replacement bypasses the loop. One `ReplaceNodeText` without a selection takes the direct path. The latter requires a representable nearest block width when present and enough offset headroom for the replacement (`text::fits`). It succeeds exactly for live text, inline code and code block targets. On success it changes only the specified field, preserves the forest, roots, placements and allocator, and emits the common-prefix/suffix replacement records at the visible position or an empty log for a hidden target. On failure the node map, roots and next ID are unchanged. |
| [Initial conditions for a mixed batch](initial.rs) | An input-only sufficient condition establishes replacement eligibility after every successful prefix. Reparenting a text block preserves the nearest text block of its inline descendants. Writing a text field preserves the editable nodes and increases any block’s cursor width by at most the new field’s scalar count. The induction accounts for the IDs used by each successful prefix without assuming room for later wraps. |
| [Mixed staging](mixed.rs) | The production loop accepts any finite interleaving of direct `InsertText`, code block `InsertHardBreak`, same-code-block `Delete`, `ReplaceNodeText`, `WrapInQuote` and `WrapInList` under the conditions below. A replacement appends exactly its own records. A wrap preserves the accumulated log. Finalization leaves it intact. Applying the complete log preserves the bounds, block ID and affinity of every initially valid position. Successful batches consume two IDs per new list, one per other wrap and none per insertion, deletion or replacement. An error discards the entire staged batch. |
| [Initial conditions across transactions](transactions.rs) | For replacement and wrap batches with a tracked selection and sufficient width and ID space across the planned sequence, `from_initial` derives each call’s preconditions from the original document and the complete input sequence. At each prefix the next ID equals the initial next ID plus the IDs consumed by successful batches. A rejected batch consumes none, including when earlier edits within it allocated staged nodes. |
| [Sequences of transactions](transactions.rs) | Starting with a sound document and a valid selection, any finite sequence satisfying `transactions::supported` preserves soundness and selection validity at every prefix. Calls may mix eligible code block insertions, text replacements, quote wraps and list wraps in any order. Concatenating the successful change logs maps the initial selection to the actual final selection and preserves the bounds, block ID and affinity of every initially valid position. Rejected calls leave the document and selection unchanged and contribute no records. |
| [Single replacement with a selection](trace.rs) | The selected path validates the span, copies the document, replaces the field and commits the mapped selection. Either endpoint can be in any text block. Under the [structural width bound](structural_width.rs) it succeeds exactly for valid endpoints and a live editable target. For an editable target with a nearest text block, a tighter bound also suffices. The block width and the width minus the old field length plus the new length must fit in `usize`. The selection validation prerequisites still apply. Failure preserves the document and selection. |
| [Code block replacement log](replacement.rs) | For a successful production `write_result` on a live code block in a sound document, with both scalar lengths fitting in `usize`, `code_write` proves the resulting text and the exact ordered records. The longest common prefix and the longest nonoverlapping common suffix are unique. The log deletes the old middle and inserts the new middle at the prefix boundary, omitting empty changes. The sequence proof uses this lemma for both staged and lone replacements. |
| [Replacement change sets](trace.rs) | Under the same target and width conditions, both the direct and selected paths return records that map every initially valid position to an in-bounds position with the same block ID and affinity. A cursor walk cannot reach a target belonging to a different text block. Positions in other blocks and their block widths are unchanged. A target skipped by the cursor walk, such as an image description, produces no records. |
| [Cursor positions after wrapping](wrapping.rs) | The wrapper preserves each existing text block and inline node’s kind and ordered children. Paired cursor walks have equal widths even when the node count changes. Every in-bounds position stays in bounds through any finite chain of sound documents satisfying this preservation condition. |
| [Placement after moves](placement.rs) | For a valid forest with valid placements, a structurally legal single move or suffix transfer preserves placements if the destination accepts each moved root and moving a strong or emphasis node into a link context only occurs from an existing link context. This sufficient condition excludes some safe moves. Images and blocks reset link context. |
| [Appending an existing block](../crates/stratalith-document/src/document/relocate.rs) | Given an indexed forest and matching roots, the production helper used for quote and list wrapping checks both IDs, block kind, parent compatibility and cycles. Errors preserve the document. Success puts the block last, including within its old parent, preserves the forest and allocator, and preserves valid placements without a separate link-context precondition. |
| [Single-node relocation](../crates/stratalith-document/src/document/relocate.rs) and [forest proof](forest.rs) | Given an indexed forest, matching roots, a live source, a destination outside the moved subtree and an index valid after unlinking, relocation preserves the forest, IDs, node kinds and allocation counter. Only the moved node changes parent. Each sibling list follows the specified removal and insertion order. The production sibling search returns the first matching index for a live linked node. Lifting a child immediately before or after its parent derives the insertion index from that search. |
| [List relocation steps](forest.rs) | Given the stated parent chains at the point of relocation, indentation appends to a nested list under a distinct sibling. Outdent inserts immediately after the containing item in the outer list. Both preserve the forest and derive the cycle and index conditions. |
| [Stack traversal](../crates/stratalith-document/src/document/walk.rs) and [walk traces](traversal.rs) | Starting from one live node in a valid forest, each pop returns the indexed node and descending pushes its children in reverse order. The production next function returns None exactly for an empty stack. Given a callback that accepts each node and preserves its ID, a successful call extends the trace by a callback-compatible step. The number of successful calls is bounded by the live node count. Any finite prefix following these transitions visits only live IDs, at most once each, even when some branches are skipped. If the stack ends empty, every child of each expanded node occurs exactly once after its parent. |
| [Cursor visits](../crates/stratalith-document/src/document/cursor.rs) and [node kinds](../crates/stratalith-document/src/kind.rs) | The production cursor callback preserves IDs and expands exactly the non-cursor kinds. Text, code and code blocks contribute Unicode scalar counts. Soft and hard breaks, images and inline HTML contribute one each. Containers contribute zero. Composing the callback with the stack step and measurement extends a trace with the correct ID, width and branch choice. For an indexed forest, a live root and a representable subtree width, the production length loop terminates with an empty stack and returns the sum of visited node widths. It visits exactly the root and the children of expanded visits, without duplicates. The live node count bounds recursion in the specification. The proof shows the count cannot be exhausted with work pending. |
| [Bulk transfer](../crates/stratalith-document/src/document/suffix.rs) and [paragraph join](../crates/stratalith-document/src/document/join.rs) | For a valid forest, distinct live containers, an in-range cut and a destination outside the transferred subtrees, the source retains its prefix and the destination gains the suffix in order. Only the transferred children change parent. The forest, IDs, node kinds and allocation counter are preserved. Distinct siblings satisfy the cycle condition. Transferring all children between siblings and removing the empty source deletes exactly its ID and concatenates both child lists. For any fixed width per child ID, the resulting width is the sum of both widths. After the adjacency check, the production join emits a single Join record on success. The [production length loop](../crates/stratalith-document/src/document/cursor.rs) computes the offset from the left subtree. Its specified width must agree with the initial block size map. Given a representable combined length, [cursor remapping](trace.rs) shifts right positions into the left block by that offset, preserves all other positions and keeps affinity. |
| [Subtree removal](../crates/stratalith-document/src/document/prune.rs) and [exact membership](forest.rs) | Given an indexed forest and matching root list, the production removal function preserves these invariants and the allocation counter. It unlinks one sibling in order and iteratively removes exactly the target and the nodes whose original parent chain reaches it. The target's parent survives. Other surviving entries are unchanged. A missing target leaves the map, root list and counter unchanged. |
| [Ancestor lookup](../crates/stratalith-document/src/document/ancestor.rs) | From a live node in an indexed forest the production loop reads parent links and checks the actual kind to find the nearest paragraph, heading or code block, including the start itself. It returns None if none exists. Strictly decreasing ranks exclude repeats, so the live node count guard cannot cut off the search. |
| [Editable fields](../crates/stratalith-document/src/document/text.rs) and [replacement](trace.rs) | The production mutable lookup selects only text, inline code and code-block contents. The production replacement function distinguishes missing IDs from incompatible fields. Both errors preserve the arena’s node map, allocation counter and the sequence of changes. A live editable target without an enclosing text block receives the new value without cursor records. The visible and hidden replacement proofs connect this reference to the write and cursor records. Both preserve the forest, roots, IDs, non-text metadata and all other nodes. For visible targets the new subtree width equals the old width minus the old field length plus the new field length, in Unicode scalars. For hidden targets the block width, all offset lookups within that block and the entire prior change buffer stay unchanged. |
| [Document-wide placement](placement.rs) and [empty document](../crates/stratalith-document/src/document/tree.rs) | The constructor used by Document::new establishes an empty indexed forest with matching roots and valid placements. Given the operation preconditions and valid initial placements, supplied-ID insertion and subtree removal preserve root eligibility, parent-child compatibility and the link nesting rule for every live node. Surviving nodes retain their parent and kind, so their ancestor link context is unchanged. |
| [Placement validation](../crates/stratalith-document/src/document/placement.rs) and [node kinds](../crates/stratalith-document/src/kind.rs) | In an indexed forest the validator checks top-level eligibility, parent existence, child compatibility, link nesting and the insertion index. Links inside formatting inherit the nearest link context. Images and blocks end that context. The result specifies the exact error, including precedence when several checks would fail. |
| [Supplied-ID insertion and recording](../crates/stratalith-document/src/document/offset.rs) and [inverse cut](cut_width.rs) | For an indexed forest with matching roots, representable new node width and room for that width in the parent’s nearest text block, successful insertion preserves the forest. Each existing subtree gains the new node’s width exactly when its cursor walk visits that node. Any appended insertion record starts within the old block and its positive length equals the actual increase. Rejection preserves the tree, allocation counter and log. Inside this helper placement errors precede availability checks. The outer transaction first screens for retired IDs. A supplied ID of u64::MAX returns NodeUnavailable after valid placement. |
| [Width after subtree removal](cut_width.rs) | For every surviving root, its cursor width decreases by the removed subtree width exactly when the old cursor walk visited that target. Otherwise the width stays unchanged. Given the removal preconditions, a strict nearest text-block ancestor survives. The immediate deletion record has a positive in-bounds range whose length equals the decrease in that block’s width. If no record is appended, that block’s width is unchanged. |
| [Node change records](../crates/stratalith-document/src/document/offset.rs) | Given an indexed forest and a representable containing block width, post-insertion recording and subtree removal each preserve the prior log and append at most one change. A visible non-root cursor node contributes its own positive width on insertion. A visible non-root subtree contributes its full positive width on deletion, measured before pruning. Removal also requires matching roots, preserves the forest and allocation counter, and leaves the tree and log unchanged on a missing ID. |
| [Block offsets](../crates/stratalith-document/src/document/offset.rs) | Under the subtree length preconditions, the same scan stops before measuring the target. A hit gives the sum of the preceding visit widths with downstream affinity. The offset plus the entire target subtree width fits in the block, including for inline containers. A miss gives a complete visit trace excluding the target, including the case of a descendant hidden by an image. |
| [Coordinates](../crates/stratalith-document/src/coordinates.rs) | Insert/delete and split/join round trips, boundary selection, scalar-to-byte offsets and intersection of a deletion with a leaf. |
| [Transaction staging](../crates/stratalith-document/src/stage.rs) | For callbacks callable on reachable states, the production loop consumes edits in order. A successful result comes from finalizing the state after all edits, including an empty batch. An error comes from the next edit after a successful prefix. The loop returns immediately on that error. |
| [Cursor snapshots](../crates/stratalith-document/src/document/cursor.rs) | For a live root in an indexed forest with representable cursor width, the snapshot concatenates text and code in cursor traversal order, emits LF for each break and U+FFFC for each image or inline HTML node, skipping their descendants. Its Unicode scalar count equals the subtree cursor width. |
| [Removal fallback](../crates/stratalith-document/src/document/removals.rs) | In an indexed forest with matching roots, the first paragraph, heading or code block in root order and depth-first preorder supplies a live destination at offset zero with downstream affinity. The search returns no destination if every root search is empty. |
| [Edit preparation](../crates/stratalith-document/src/document/removals.rs) for [production edits](../crates/stratalith-document/src/command.rs) | The empty pending buffer has no cutoffs. Given an indexed forest with matching roots and representable widths, and a valid buffer with cutoffs within the current log, preparation preserves that bound. Node removal captures against the current log, node insertion preserves both buffers, and every other edit finalizes pending records before mutation. |
| [Removal guard](../crates/stratalith-document/src/document/removals.rs) and [block classification](../crates/stratalith-document/src/kind.rs) | Given a valid pending buffer and an indexed forest with representable text-block widths, missing IDs and inline nodes leave the buffer unchanged. For a live block, the guard establishes the subtree capture preconditions and uses the supplied change slice’s length as the cutoff. |
| [Subtree capture](../crates/stratalith-document/src/document/removals.rs) | Given a live root in an indexed forest with representable text-block widths and a valid pending buffer, the traversal visits the root and all descendants without duplicates. The resulting keys are exactly the previous keys plus the visited text blocks. Existing snapshots and cutoffs are unchanged. New snapshots follow preorder, contain the cursor rendering and use the supplied change index. |
| [Deferred block removals](../crates/stratalith-document/src/document/removals.rs) | The first snapshot and change index for each ID survive repeated captures. Filtering preserves order and compares original indices against each block’s cutoff. For an indexed forest with matching roots and representable text-block widths, finalization looks up each ID in the staged arena. Live text blocks emit diffs against their cursor snapshots. Missing IDs and IDs reused for other kinds emit removals with the computed fallback. Diffs precede removals in first-capture order within each group. The buffer ends empty. |
| [Selection mapping and commit](../crates/stratalith-document/src/commit.rs) | Given a staged document, a change trace satisfying the block-size transitions and two initially valid endpoints, the production commit installs the staged document and both mapped endpoints on success. This trace also permits block removal without a destination. Mapping stops at the first such removal affecting an endpoint and reports its block ID. Anchor is checked before focus. If either mapping fails, the original document and both endpoints remain unchanged. With no tracked selection, commit installs the staged document directly. |
| [Change sets](../crates/stratalith-document/src/remap.rs) and [induction](trace.rs) | For any finite sequence of the six change variants satisfying the length transitions, an in-bounds cursor stays in bounds. Fragment insertion can adopt the caret's affinity. The success-only induction requires a valid removal destination. Text replacement finds the longest equal scalar prefix and longest non-overlapping equal suffix. The changed middle reconstructs the new string. The production helper assigns the requested string to the borrowed node field. Without a cursor location it preserves the change buffer. With a location it appends the corresponding deletion and insertion in order, omitting empty changes. For a replacement following any valid change trace, `map_replacement` preserves the prior records, extends the sequence of block sizes and proves the production remapping loop keeps the original cursor in bounds when the old span fits the block and the new block length is representable. |
| [History](../crates/stratalith-history/src/undo.rs) | For a valid history, successful Undo then Redo targets the same group and restores the boundary with grouping closed. A missing target or failed callback preserves the entire history. [Recording and replay](history_cycle.rs) include both saved selections and the logical clock. |
| [Local history prefixes](history_trace.rs) | Under the conditions [below](#session-selection-and-local-history), any finite sequence of local history events preserves group order, session ownership and the clock bound, with exact transitions at every prefix. This trace treats replica acceptance as a callback result. |
| [Staged command history](#history-publication-for-staged-commands) | Under the callback and capacity conditions, submission reserves IDs for the final steps and publishes their local history in order. An empty batch or an error preserves history, selection and clock, even after a successful private prefix. Replica rollback remains a separate obligation. |
| [Selective undo and redo](document_cycle.rs) | For a committed group satisfying the [replica conditions](#selective-undo-across-the-document-log-and-text-nodes), a local Undo followed immediately by Redo restores the saved selection, history boundary, active flags and visible Unicode text of each replica node. The log gains two records. General tree reconstruction and resolution of selection handles remain open. |
| [First local group](first_local.rs) | For a [first insertion into the initial paragraph](#first-insertion-undo-and-redo), the staged and published trees agree on content, IDs, shared keys and change records. Each bounded Undo or Redo prefix determines the saved span, tree, dependencies and eligibility to continue typing. An unavailable request preserves the state. |
| [Writer heads](head_delivery.rs) | Given the [log invariant](head_log.rs), each writer contributes exactly its greatest recorded ID to the production dependency vector, in writer byte order. [Successive selective deliveries](first_chain.rs) maintain that invariant from the first patch through every prefix. |
| [Delivery prefixes](document_trace.rs) | Each prefix of any finite sequence of document-level `SetUndone` deliveries preserves the relation between document and per-node logs. Duplicate and rejected requests preserve both logs and all effects. Equal sets of committed writes yield equal winning flags for shared patch targets. |
| [Binary input](../crates/stratalith-codec/src/reader.rs) | Byte slices and little-endian u32 reads consume the specified bytes on success and preserve input on failure. |
| [Draft selection header](snapshot_header_roundtrip.rs) | The [production codec](../crates/stratalith-core/src/engine/snapshot_header.rs) writes the five little-endian words exactly when both ordinals and scalar offsets fit u32. Decoding recovers ordered endpoints, both affinities and any trailing bytes. Every accepted header re-encodes identically. Short headers and reserved flag bits are rejected. |
| [Draft strings](snapshot_field.rs) | A failed field write preserves prior bytes and a failed read preserves the cursor. The [UTF-8 validator](../crates/stratalith-codec/src/utf8.rs) accepts exactly complete sequences of Unicode scalars. A successful write followed by a read recovers the exact scalar sequence or absence marker and leaves any suffix untouched. Empty and absent strings are distinct. |
| [Node records](snapshot_record.rs) | The [emitter](../crates/stratalith-document/src/binary/emit.rs) and [parser](../crates/stratalith-document/src/binary/payload.rs) agree with the [byte layout](../crates/stratalith-document/src/binary/layout.rs) of all 18 tags, their attributes and child counts. [Prefix uniqueness](payload_injective.rs) recovers the field values and the record boundary independently of subsequent bytes. |
| [Draft tree reconstruction](../crates/stratalith-document/src/binary/shape.rs) | On arbitrary input the production decoder starts from the empty forest, fills positions in preorder and keeps every successful prefix sound. Each insertion consumes one fresh ID and at least five bytes. Success requires a complete root count, no pending children and no trailing data. A missing header, incomplete record, trailing bytes or another pending node after `u32::MAX` insertions yields `Ok(None)`. A placement failure returns `Err`. |
| [Document Tree round trip](restore.rs) | For a [storable](restore_model.rs) forest with any prefix bytes, a successful [write](../crates/stratalith-document/src/document/persist.rs) preserves the prefix. Reading the body succeeds and yields a [bijection](restore_equiv.rs) preserving all roots, parent links, sibling positions, kinds and attributes. The proof derives the preorder witness from the source alone. Returned errors on this domain are limited to output capacity and reservation errors. |
| [Draft endpoints](restore_selection.rs) | Given two in-bounds block positions with u32 scalar offsets on a storable tree, with each referenced text block’s full cursor width fitting `usize`, successful encoding and restoration preserve the anchor and focus under the same bijection as the tree. Both the block coordinates and resolved node coordinates agree, including offsets and affinities. The resulting span passes the production validator and retains [range order and direction](restore_span_order.rs). Session-owned handles and replica initialization remain open. |
| [Draft after structural transactions](structural_checkpoint.rs) | The [initial format bounds](#saving-a-structural-prefix) suffice for any chosen prefix of tracked structural transactions. The saved tree and selection are those published by the last successful request, or the starting state if none succeeded. A returned error is limited to output size or reservation failure. |
| [Normalization](../crates/stratalith-markdown/src/parser/normalize.rs) and [columns](../crates/stratalith-markdown/src/parser/blocks/columns.rs) | CRLF, CR and NUL normalization, indentation and tab expansion under the stated bounds. |
| [Block markers](../crates/stratalith-markdown/src/parser/blocks/markers.rs) and [emphasis](../crates/stratalith-markdown/src/parser/inlines/delimiters.rs) | Maximal marker runs, ATX prefixes, thematic breaks, bullet and decimal list markers, fence conditions, flanking given neighbor classes, the rule of three, nearest compatible opener and delimiter consumption. Callers supply the line context and Unicode classifications. |
| [Fence emission](../crates/stratalith-markdown/src/serialize/fence.rs) | The selected width is the smallest allowed width longer than every marker run in the body. |
| [WASM input](../crates/stratalith-wasm/src/input.rs) | The initial slice is empty. A successful resize returns the requested length, retains the common prefix and zeroes new bytes. Final contents follow the returned mutable slice. Lengths over `isize::MAX` fail. Every failure invalidates the input and clears its length. A read of invalid input returns `None`. |
| [WASM positions](../crates/stratalith-wasm/src/utf16.rs) | Counting UTF-16 units and looking up byte boundaries are inverse on scalar boundaries. A missing boundary returns None. The caller provides UTF-8 bytes from Rust strings. [Patch bounds](../crates/stratalith-wasm/src/patch.rs) preserve scalar boundaries and reconstruct the new byte sequence exactly. |

The Verus total includes loop and termination obligations and generated methods.
It is not a percentage of the editor covered by proofs.

## Public transaction API

The production [`Transaction<H = DocumentEdits>`](../crates/stratalith-document/src/transaction/dispatch.rs)
stores an edit vector and a `PhantomData<H>` marker. The public
`Transaction::new` fixes the default [handler](../crates/stratalith-document/src/document/handler.rs)
to `DocumentEdits` (`Handler<Commands>`). Its error type is `EditError`.
The public `stage` and `apply` methods are generic over `H: EditHandler`.
Verus checks their production bodies, including the insertion ID check
and the calls to `Document::stage_edits` and `Document::apply_edits`.

### Collecting edits

`Transaction::new` calls the same `Transaction::<H>::collect` used by
the generic proofs. Both accept `IntoIterator<Item = Edit>`. For the
proof, `Transaction::supported` requires every iterator permitted by
the input's `into_iter` contract to satisfy the `IteratorSpec` laws
(`obeys_prophetic_iter_laws`). The `collected` postcondition identifies
such an iterator and equates the stored sequence to its entire remaining
input in order. [`from_vec` and `array`](construction.rs) discharge the
requirement for `Vec<Edit>` and `[Edit; N]` at any length, including zero,
and prove that `Transaction::new` preserves the exact sequence.
Other iterator types need their own evidence for the iterator laws.

### Dispatch and scope

On a sound tree, `can_stage` and `can_apply` allow any batch rejected by
the [retired-ID check](#node-identity-across-revisions). For inputs that
pass this check, the caller establishes one of the following conditions.

- [Structural batches](structural_batch.rs) include node insertion,
  subtree removal and whole-field text replacement. The width bound also
  establishes checkability of a supplied selection.
- [Code batches](mixed.rs) cover edits to code blocks interleaved with
  quote and list wraps. [Plain batches](plain.rs) cover direct insertions
  into eligible text blocks. For these paths the caller of `apply`
  establishes checkability of any supplied selection.

The `staged` and `applied` contracts describe the resulting tree and
records for each class. A successful application with a selection maps
both valid input endpoints to valid output endpoints. A failed application
preserves the node map, root order, next ID and any supplied selection.

[`construction::initial`](construction.rs) starts from the production
empty tree and collects two edits from an array. The first creates the
sole root paragraph with ID 0. The second inserts its sole text child
with ID 1. The proof derives the width bound from the string's UTF-8
byte length and the second insertion's legality from the first insertion.
For any Rust string, both preview and application without a selection
succeed, with exactly these two nodes, the original text and next ID 2.
Empty text keeps the child and produces no records. Nonempty text produces
one `Change::Insert` at offset zero with the Unicode scalar count.

In [`Staged::apply`](../crates/stratalith-document/src/document/wrap.rs),
the proofs at both calls to the direct text and deletion handlers rule
out `Ok(false)` under the staged precondition. This is the branch that
would call `EditHandler::other`. The
[ordinary fallback](../crates/stratalith-document/src/document/edit.rs)
implements `Fallback` for `Commands` outside the driver. Consequently the
construction proof checks `new` with the default marker, while the
execution proof above uses the shared collector and an arbitrary
`H: EditHandler`. Verification of general commands and arbitrary mixtures
of the classes above remains open. Where the generic contracts establish
only rejection, the precise error payload remains open too.

### Previewing node edits

The public [`Transaction::stage_nodes`](../crates/stratalith-document/src/transaction/dispatch.rs)
takes the transaction returned by `Transaction::new`. Its scan accepts
exactly the [structural shape](structural_batch.rs), including an empty
sequence. Every entry must be `InsertNode`, `RemoveNode` or `ReplaceNodeText`.
Any other variant anywhere in the batch returns
`EditError::IncompatibleBlockContents` before staging begins. For an
accepted shape, the same vector passes to `Transaction::stage` with
[the production projection handler](../crates/stratalith-document/src/document/handler.rs).
This path needs no general editor fallback.

The caller supplies a sound source. For a structural batch that passes
the insertion ID check, the caller must also prove the [width bound](structural_width.rs).
The result then satisfies `structural_batch::outcome` for the original
sequence, including the returned tree and ordered records on success.
An unavailable insertion ID causes rejection. The source is borrowed
throughout. The [API tests](../crates/stratalith-document/tests/stage_nodes.rs)
compare the two preview entry points on a Unicode batch and cover a
retired ID, retry and a mixed command after a valid insertion.

### Combining transactions from the initial tree

[`public_run::run`](public_run.rs) calls the shared collector and the
public `apply` method for each vector in a finite sequence. Its starting
state is a sound document with a valid directional selection. The
[batch classes](public_targets.rs) are checked just once against this
initial document. A request may belong to either class, including both
for an empty batch.

* Direct insertions target code blocks or paragraphs and headings with
  exactly one text or inline code child. An inline code target requires
  upstream affinity here because a downstream insertion can move outside
  the mark when the text ends at the requested offset. Hard breaks target
  code blocks.
* Code block insertions, hard breaks and deletions within a single code
  block can be mixed with quote and list wraps in any order. This class
  excludes whole-field replacements, which have separate width premises.

[`after_code`](plain_targets.rs) derives the preservation of the ordered
children of an existing inline block from the changes to parents and
sibling order. Even a list created earlier in the same batch cannot be
that block. Together with `after_plain`, this preserves the target kind,
leaf ID and metadata. The induction uses `transfer` before each call.
It requires no assumptions about the outcome of previous calls.

For every prefix, `trace` ties the actual response and state to `step`.
Offsets use the text at that step. The target and ID checks include
newly created lists and exhaustion. A rejection preserves the document
and selection exactly. Success specifies the content, structure,
allocator and ordered records through `plain::result` and `plain::log`
or `code_result` and `exact_result`. Between **any two** prefix boundaries,
`interval` concatenates only committed records. The result maps both
endpoints to the later selection and every valid saved position to a
valid position in the same block with the same affinity. Previously
live IDs remain live and retired IDs remain absent. The trace covers
document transactions. Editor history, replication and other command
classes still need their own composition proofs.

[`from_paragraph`](public_run.rs) derives the starting conditions for
this induction from [`construction::initial`](construction.rs). For an
arbitrary string and two scalar offsets within it, `selectable` proves
both positions are valid in the newly created paragraph. Either affinity
and either endpoint order are allowed, including coincident endpoints
in empty text. Each subsequent batch may contain insertions in that
paragraph or consist of wraps. Its classification depends only on the
requests. The returned trace starts immediately after creation, whose
two-node tree and change set are specified separately.

The regression test `public_previews_and_commits_agree_across_mixed_batches`
uses the default command handler. It saves a backwards selection across
a paragraph and code block at every revision. It compares each preview
with the committed document, checks rollback after a rejected wrap and
replays the public selection mapping from each saved revision.

## Node ID exhaustion

The arena uses a monotone `u64` counter and a map of live nodes. It has no
free list. Removing a node leaves the counter unchanged.
[`restore_after_allocation`](check.rs) removes a live node, attempts one fresh
allocation, then restores the saved node through `register_node`. When the
allocation succeeds, the new node survives restoration under a different
ID. When it fails, restoration recovers the exact original map and counter.
This is a storage operation. The [transaction entry check](#node-identity-across-revisions)
controls when an ordinary edit may reuse an ID.

[Fresh insertion](../crates/stratalith-document/src/document/wrap.rs)
validates placement first. For a valid placement, `insert_fresh` returns
`DocumentError::NodeIdExhausted` exactly at `u64::MAX`. Either error
preserves the whole document. For an [explicit ID](../crates/stratalith-document/src/document/offset.rs),
the insertion helper rejects a duplicate, a skipped number or the reserved
maximum with `NodeUnavailable(id)` after validating placement.
The [decoder](../crates/stratalith-document/src/binary/shape.rs)
starts at zero and checks its own `u32::MAX` node limit before each fresh
insertion. It cannot reach the `u64` limit, even when the source tree's
counter was exhausted at save time.

The [document helpers](../crates/stratalith-document/src/document.rs)
for top-level insertion and copying convert a missing fresh ID to
`DocumentError::NodeIdExhausted`. The [builder](../crates/stratalith-document/src/builder.rs)
propagates insertion errors and publishes captured IDs only after completing
the tree. These callers and the builder's recursion are outside the arena proof.

### Quote and list transactions

The [dispatcher](../crates/stratalith-document/src/transaction/dispatch.rs)
accepts any counter value for a sound document and a batch of wraps.
A supplied selection must be checkable, so the cursor width of each
referenced live text block must fit in `usize`. Invalid endpoints reject
application before staging. For a valid selection or no selection,
`stage` and `apply` each succeed exactly when both conditions hold.

- Every source is a paragraph or heading. An existing-list target names
  a list present at entry or created by a strictly earlier edit in the
  same batch at the predicted ID (`mixed::batch_targets`).
- The mathematical sum of the starting counter and the [wrap costs](wrapping.rs)
  is at most `u64::MAX`. An empty transaction succeeds even at exhaustion.

The [production helper](../crates/stratalith-document/src/document/wrap.rs)
checks the cost of each wrap before allocating its first node. This
discharges the one-ID preconditions of `insert_wrapper` and `append_item`.
For an eligible source, insufficient space yields `MoveError::NodeIdExhausted`
even if an existing-list target is invalid. The [handler](../crates/stratalith-document/src/document/handler.rs)
maps that error to `EditError::Document(DocumentError::NodeIdExhausted)`.
The generic transaction proofs compare success and failure without
specifying the first error payload.

[`exhaustion_run::run`](exhaustion_run.rs) calls `apply` with a tracked,
initially valid selection for any finite sequence of wrap-only transactions.
The caller reserves no IDs. It continues after rejection and records the
actual responses and states in ghost data. At every transaction boundary
the tree is sound and both endpoints, including affinities, are unchanged.
A failed batch preserves the entire input state even after earlier staged
allocations. A successful batch emits no position changes and satisfies
the predicted parent, root and child order and exact allocation count.
Between any two boundaries, all earlier live IDs retain their payloads,
gaps below the earlier counter stay absent, and exactly the intervening
counter range is added. Every earlier in-bounds cursor stays in bounds at
the same block, offset and affinity. For equal edit sequences,
`preview_agreement` also proves agreement of preview and tracked application
on success or failure and, on success, on the tree, payloads, next ID and
ordered records.

[Regression tests](../crates/stratalith-document/src/document/exhaustion.rs)
call `Transaction::stage` and `Transaction::apply` to exercise the last
usable ID, moves at exhaustion and rollback during wrapping, splitting,
linking and fragment insertion. The general command fallback, including
those split, link and paste paths, still needs a proof.
The ID checks do not guarantee that a heap allocation succeeds.

## Node identity across revisions

Interpret a `NodeId` within one document. The number alone cannot distinguish
equal IDs from different documents. The allocator issues consecutive u64
values and its map contains only live nodes. The logical identity of a moved
node survives a temporary removal in a batch, including a node first
allocated by that batch. [`Document::previously_issued`](../crates/stratalith-document/src/document/identity.rs)
tests whether the number is below the next ID. This includes deleted and
hidden nodes. `Document::node` checks current membership. The caller must
establish shared key provenance.

**Ordinary edits.** The [entry check](../crates/stratalith-document/src/document/identity.rs)
scans all insertions against the starting revision. It returns
`NodeUnavailable` for the first ID below the allocator cursor and absent
from that revision, before selection checks, placement checks or any earlier
edits. The [production dispatch](../crates/stratalith-document/src/transaction/dispatch.rs)
uses this check for both preview and application. This changes the public
behavior of `Edit::InsertNode` across transactions. Duplicate live IDs, skipped
numbers and the reserved maximum remain subject to the staged insertion
checks. The [removal proof](retirement.rs) connects a subtree cut to both
rejection paths. It includes a reachable example starting with the empty
forest and removing a quote containing a paragraph. Its general rejection
lemma permits any intervening revisions with a nondecreasing allocator
where the old ID is still absent.

**Shared identity.** A [projection](../crates/stratalith-document/src/transaction/projection.rs)
owns one Document Tree. Its additional ordered map stores only identity
metadata, one entry per shared key ever assigned a local number in this
session. Hiding a node retains the entry. A cloned Document contains no
restoration permission. The map uses space proportional to lifetime
assignments. A key lookup costs logarithmic time. A batch stages only new
bindings and avoids copying prior assignments.

1. [Initialization](../crates/stratalith-document/src/document/seed_ids.rs)
   uses the [complete preorder](preorder.rs) of a sound forest. A stable
   callback must give distinct keys to all live nodes for success. Failure
   reports the first missing or repeated key in that order. Success gives
   an injective map with exactly the original live IDs as its values.
2. [Approval](../crates/stratalith-document/src/document/registry.rs)
   requires the original key for every ID below the initial cursor. A fresh
   assignment must use a new key and the next number below `u64::MAX`.
   Repeating the same reserved pair consumes no further number. The tree
   still checks that a node was removed before reinsertion.
3. [Reservation and publication](../crates/stratalith-document/src/document/reservations.rs)
   implement the ordered check over insertions, removals and text replacements.
   Unsupported edits fail. [Induction](reserved_ids.rs) relates every insertion
   to its key and every new binding to an insertion. The new keys are disjoint
   from the old keys. The merged map retains all previous entries and is
   injective below the initial cursor plus the number of new assignments.
4. [The production write path](../crates/stratalith-document/src/document/project.rs)
   requires a stable total key lookup, lawful comparison matching equality
   and an initially valid map. At the callback boundary, a failed check
   preserves both inputs. A write error preserves the map and propagates the
   write's document result. Success publishes exactly the union above.
   For the actual `apply_edits` callback, the composed proof covers binding
   rejection, structural batches as detailed below, and a single
   `ReplaceNodeText` under `trace::replacement_fits` on a sound document.
   The single replacement preserves the tree and allocator,
   establishes the exact text and change records on success, and preserves
   the node map and roots on failure.
5. The [public methods](../crates/stratalith-document/src/transaction/projection.rs)
   call the preceding functions. `ProjectedDocument::new` establishes
   coverage, injectivity and the ordered map's well-formedness. The
   read-only `Deref` returns a reference to the projection's Document Tree.
   `assigned` returns the original local ID for a known key, including
   while its node is hidden. `apply` checks reservations in input order
   before writing. An unavailable ID gives `EditError::Document` with
   `NodeUnavailable(id)`. An unsupported command gives
   `IncompatibleBlockContents`. The first reservation error wins and
   leaves the entire projection unchanged. Neither error needs the
   writer's width bounds when the reservation already fails.
6. [The shared-key proof](projection.rs) establishes comparison laws for
   `OperationId` and rejection of an older ID paired with a missing or
   different key anywhere in a batch. It invokes `new`, `assigned`,
   `apply` and `assigned` again to show that opening a fresh projection
   over a tree lacking that ID cannot grant permission to restore it.

The [production handler](../crates/stratalith-document/src/document/handler.rs)
shares the conversions for document, position, replacement and move errors
between ordinary transactions and projections. Only ordinary transactions
can dispatch other commands to the [general editor](../crates/stratalith-document/src/document/edit.rs).
The projection rejects such commands during reservation. Its fallback
also returns an error without writing. Both paths use the same tree,
staging loop and text writer.

### Local IDs and shared keys

[`NodeIdMap<T>`](../crates/stratalith-document/src/document/node_map.rs)
indexes values by a document's `NodeId`. `new` and `default` create an
empty hash map. On a well-formed map, `get` returns the value exactly
when the ID is present. `insert` returns any previous value, updates
only that ID and preserves well-formedness. Removing a node from the
tree leaves the independent map unchanged.

The replica's [`NodeMap`](../crates/stratalith-core/src/collaboration/tree/bindings.rs)
uses this map for `shared_id` and an ordered map for `local_id`. The two
lookups are inverses on registered pairs. `bind` adds a pair when both
ends are free. Repeating a pair succeeds unchanged. A conflict at either
end fails unchanged, leaving any unused end free. `required` reports
`UnrepresentableDocument` when a local ID has no registered key.

The [registration trace](binding_trace.rs) starts empty and calls `bind`
and both lookups for every request in a finite vector. At every prefix
the maps represent exactly the set obtained by accepting each pair
`(i, k)` for which every previously accepted `(j, l)` satisfies
`(i == j) == (k == l)`. Each reply follows this rule, including after
rejections. Pairwise consistent input installs every requested pair.

For a valid map and a sound document, [`NodeMap::project`](../crates/stratalith-core/src/collaboration/tree/binding_projection.rs)
proves the stability of the lookup supplied to `ProjectedDocument::new`.
Coverage gives distinct keys for all live IDs by the inverse property.
Missing coverage yields `UnrepresentableDocument`.
On success the tree is unchanged and each initial assignment agrees with
the reverse lookup restricted to live IDs. Given a pairwise consistent
request list, [`binding_input::project`](binding_input.rs) establishes
success exactly when the requests mention every live node.
Extra pairs remain in `NodeMap` and confer no permission
to restore absent nodes in the new projection. Later writes retain
historical assignments as described above.

The forward index uses the private numeric representation of `NodeId`
inside the document crate. The reverse index is a `BTreeMap`, so
lookups and insertions there take logarithmic time. They rely on the
[comparison laws](operation_order.rs) of `OperationId`. No hash or
equality axiom for a user-defined key is needed.

### Rebuilding visible assignments

The projection is the authority when a key reappears.
[`bind_visible`](../crates/stratalith-core/src/collaboration/tree/rebind.rs)
reads the permanent assignment before consulting the allocator. A known
key leaves the iterator untouched, even if the node is hidden. An unknown
key needs an iterator satisfying the Verus iterator laws. It consumes
one ID when available and reports `NodeIdExhausted` otherwise.
[`previously_issued`](../crates/stratalith-document/src/document/identity.rs)
rejects reuse of any issued number for an unknown key, even a number
absent from the live arena. A collision leaves the candidate map intact
and returns `NodeUnavailable`. The consumed candidate is private to
the attempt. Publication and the lifetime of the replica are separate
obligations.

The [allocator](../crates/stratalith-document/src/document/unissued.rs)
establishes the iterator laws directly. The number of remaining items
is `u64::MAX - next_id`. A produced item at offset `i` has number
`next_id + i`. The [numbering proof](numbering.rs) calls the public
allocator through the projection and passes that iterator to the same
binding function used by the replica. Given an injective historical
map below the allocation frontier and a sequence of distinct visible
keys, each prefix includes exactly the bindings visited so far. A new
key gets its initial frontier plus the number of preceding new keys.
The first new key beyond capacity fails, with the successful prefix
unchanged. A historical key succeeds even at the limit. The proof
does not require the iterator to fit in a vector or the number of
remaining IDs to fit in a platform-sized integer.

The [replay proof](rebind_trace.rs) starts at the public projection
constructor, inherits the [batch trace](projection_trace.rs) assumptions
and considers any query sequence after the last batch. It calls
`bind_visible` with an empty iterator, including for duplicate and
unknown keys. A key assigned at any intermediate revision and queried
at the end is recovered in both directions. An unknown key is rejected.

### From the committed log to a visible traversal

The structural branch of `Replica::apply_to` calls
[`History::update`](../crates/stratalith-core/src/collaboration/tree/rebuild.rs).
Its inputs include the operation log, the undo table at the current
revision and an ordered index of structural operations. The document
remains the editing and persistence model. This path projects the
replica's state into that document without a Markdown conversion.

1. [Index maintenance](../crates/stratalith-core/src/collaboration/tree/structural_index.rs)
   adds a stamp exactly when an applied patch contains a kind, placement
   or removal. [Index coverage](structural_log.rs) holds at initialization
   and is preserved when an indexed log appends a record matching the
   submitted ID and structural classification. It implies every stamp
   names a committed structural operation with that stamp.
2. [Replay](../crates/stratalith-core/src/collaboration/tree/scan.rs)
   iterates the actual ordered set. Every stamp occurs once, in increasing
   order of sequence number and then operation ID. The
   [sorted sequence is unique](scan_order.rs) for a given set. Each
   operation comes from the log lookup. For a log with matching effects
   and an exact index, [the event sequence](log_activity.rs) contains
   every structural patch exactly once, including hidden anchors.
   Activity is defined directly by the greatest committed `SetUndone`
   targeting that patch, with the operation ID breaking ties. The proof
   shows that the cached undo lookup gives this answer throughout the
   scan. A missing log entry stops reconstruction before a write and
   returns `UnrepresentableDocument`. Exact coverage rules out this error.
3. [Patch replay](../crates/stratalith-core/src/collaboration/tree/structure.rs)
   maintains the [kind table, removal marks and placement trace](catalog.rs)
   across the processed prefix. A [direct selection rule](kind_choice.rs)
   recovers the same kind and mark for every key from the flattened
   input. The last active definition wins. If there is none, the seed
   takes precedence over the first inactive definition. That first
   definition creates a hidden anchor for a new key. The last active
   definition or removal clears or sets the mark, respectively.
   A removal leaves the recorded kind in place. The runtime uses a
   standard-library ordered set for [removals](../crates/stratalith-core/src/collaboration/tree/tombstones.rs)
   with logarithmic lookup and update cost.
4. [Site admission](../crates/stratalith-core/src/collaboration/tree/admission.rs)
   requires a recorded kind and a legal placement. The
   [ancestor walk](../crates/stratalith-core/src/collaboration/tree/placement_check.rs)
   checks the direct parent or root rule. For links, the nearest link,
   image or block determines the nesting context. A missing kind ends
   the available ancestry. The rank from the acyclic layout decreases
   on every step. The walk uses the same
   [`NodeKind::check_ancestor`](../crates/stratalith-document/src/kind.rs)
   as the public iterator adapter. The proof covers the production walk
   and that single step. The adapter over arbitrary iterators is separate.
5. A removed site must be text or inline code with a nonempty body.
   [Both reads](../crates/stratalith-core/src/collaboration/tree/text_reads.rs)
   use the same text replicas. A missing replica permits the recorded
   body to stand. An empty replica overrides it. The
   [walk trace](admitted.rs) carries admission and caret eligibility
   through subtree pruning. Each emitted site has a recorded kind
   except possibly the final repair paragraph, which gets its own kind.
   This supplies the kind premise of the [installation proof](availability.rs).
   [After materialization](removed_text.rs), every emitted removed site
   outside that repair still has a nonempty text or inline code body.

[Initialization](rebuild_initial.rs) starts with production constructors
and has no preconditions. The [seed traversal](scan_witness.rs) hides
the empty first text, visits only the paragraph and needs no repair.
The actual history update, direct publication and lookup succeed.
The result is exactly one empty root at `NodeId(0)`, with matching live
and permanent bindings, next ID one and no text change records.

`History::inputs` derives the lookup and coverage contracts from
[`document_effects::ready`](document_effects.rs), a well-formed ordered
set and exact structural index membership. Connecting every mixed
delivery and rollback to these invariants still requires a proof.
Equal stamp sets alone say nothing about the equality of patch payloads.

### From placements to a visible traversal

[Replay](replay_layout.rs) starts at the actual
[seed layout](../crates/stratalith-core/src/collaboration/tree/layout.rs).
Its input is any finite sequence of node, parent, preceding sibling and
activity flag. Each prefix has an acyclic parent relation. A child occurs
exactly once in the list for its recorded parent, including the root list
for nodes without parents. An unplaced key can already have children.
These disconnected components belong to the placement history. They are
excluded from the visible traversal until connected to a root.

* [Ancestry](../crates/stratalith-core/src/collaboration/tree/ancestry.rs)
  characterizes a cycle by reachability from the proposed parent to the
  moving node, including the zero-length path. A rank decreases towards
  the parent. Moving a subtree can raise all its ranks together.
* A cycle or an inactive move of a previously placed key leaves the entire
  layout unchanged. An accepted move removes the old occurrence first.
  [Sibling order](../crates/stratalith-core/src/collaboration/tree/child_order.rs)
  puts the key just after its anchor if still present, otherwise first.
  The order of every other sibling is preserved. Hidden anchors persist.
* The [iterative walk](../crates/stratalith-core/src/collaboration/tree/walk.rs)
  starts with the roots and visits siblings in list order. A rejected
  site contributes neither a node nor its children. For an accepted
  site the callback indicates whether it can host the caret. The
  [frontier](../crates/stratalith-core/src/collaboration/tree/frontier.rs)
  is disjoint from the output and both have distinct keys. Every
  non-root on the stack already has its parent in the output. Acceptance
  decreases the number of unaccepted keys, rejection shortens the stack.
* With no accepted text block, [repair](../crates/stratalith-core/src/collaboration/tree/caret_repair.rs)
  removes the reserved paragraph and all its descendants if present.
  It preserves the order of all other sites and appends the paragraph
  once as a root. Both paths return distinct keys with parents before
  their children.
* For a callback whose contract gives one answer per site, equal input
  placements give the same decisions and sibling lists at every prefix.
  [Walk determinism](walk_unique.rs) then gives the same visible sequence
  and repair flag. This result requires the same ordered placements and
  activity flags. The [log scan](#from-the-committed-log-to-a-visible-traversal)
  derives both from a given log, structural index and undo state.
  Agreement of those inputs across deliveries remains open.

### Updating the live map

The [structural refresh proof](visible_install.rs) starts with a sound
tree, a consistent projection and a valid live map. Agreement means
that each live node has a key in the map, the reverse lookup returns
that node and the permanent table gives the same answer. The initial
projection establishes agreement directly. This general invariant allows
extra keys in the proposed map. The [generated diff](#reconstructing-the-visible-tree)
establishes exact membership on success.

The entry point `replay_and_install` obtains distinct keys from replay.
Before each binding, [parent lookup](../crates/stratalith-core/src/collaboration/tree/rebind.rs)
returns the number assigned at the earlier parent index, or no parent
for a root. Successful installation still resolves each parent to that
same ID. The simpler `first` entry point accepts distinct keys directly.

Both take the proposed edits as input. The visible sequence must
include the original key of every initial node
whose path to the root, including the node itself, avoids all
`RemoveNode` targets. This premise refers to the initial tree and
the requests alone. No post-edit coverage premise is required.

The [coverage proof](visible_after.rs) reasons backwards about each
final node. If it has no insertion, it must have been present at every
intermediate revision. While that node survives, its original parent
also survives and still lists the node. Induction on ancestor distance
rules out a cut of any ancestor. For an inserted or reinserted node,
the reservation records establish coverage. Combining coverage with
the [numbering proof](numbering.rs) and the injectivity of permanent
assignments gives agreement on the resulting live tree.

The proof calls the replica's `Destination::install`. With no edits,
it replaces just the visible map. Otherwise it writes the batch before
installing that map. Failure leaves the map unchanged and preserves
the nodes, root order, allocator and permanent assignments. If the
iterator is exhausted during numbering, the write never starts.
The proof uses the [batch width bound](#structural-changes-and-publication)
and a fresh iterator from the current revision. The full editor must
still establish the allocator state across dependent steps.

### Reconstructing the visible tree

[Reconstruction](reconstruct.rs) connects the placement replay to
[the production loop and write](../crates/stratalith-core/src/collaboration/tree/plan.rs).
The [history path](#from-the-committed-log-to-a-visible-traversal)
supplies the visible sites, kind table and repair flag to the same
`plan::update`. It starts with a consistent projection, well-formed
assignments, an agreeing live map and fresh IDs from the current
revision. On this path [the materialized values](current_text.rs)
are related to the recorded kinds and the current replica bodies,
including when a complete plan is rejected by the write. The same
replica validity premise supplies both the visibility and body reads.

[The traversal proof](accepted_sites.rs) shows that the visibility
contract permits acceptance of each emitted site with its actual parent.
The only exception is the final reserved root when repair is needed.
In this case [materialization](../crates/stratalith-core/src/collaboration/tree/materialize.rs)
sets the reserved key to a paragraph, replacing any prior kind.
Each visit consumes its entry from the table. Only text, inline code and
code blocks read the current body. A missing text result leaves the
recorded body intact. An empty string replaces it. All other fields,
including the code block language, stay fixed. The sequence of values
in the [proof](stream.rs) is ghost state. The runtime processes one
value at a time.

Under the stated preconditions, `plan::build` succeeds exactly when
[all kinds and IDs are available](availability.rs). After repair, every
visited key must have a kind and the initial next ID plus the number
of first-time assignments must fit in `u64`. History replay proves the
first condition. Repair supplies its own kind. The proof distinguishes planning
success from successful application of the generated transaction.

1. [Sibling indices](../crates/stratalith-document/src/document/sibling_positions.rs)
   cover exactly the original live IDs. Each gives the position within
   its parent's child list or the roots. Allocation order is irrelevant.
2. [Each visit](propose.rs) resolves the parent and assigns the node ID.
   It retains a node only if its parent is retained or it is a root,
   the parent and all kind fields agree, and the old position follows
   the last retained sibling. [Kind comparison](kind_comparison.rs)
   uses the same field equality as the snapshot proof. Other sites
   produce insertions at the number of previous visits under that parent.
   That count cannot exceed the length of the prefix already visited.
3. [Subtree cuts](../crates/stratalith-document/src/document/cuts.rs)
   visit the original document in preorder. A cut starts at an unretained
   node with a retained parent, or an unretained root. The planner retains
   ancestors of every retained node. [Induction on depth](cut_coverage.rs)
   shows that the nodes outside the cuts are exactly the retained ones.
   [Membership](diff_members.rs) traces each retained ID to a visit.
   A fresh ID is above every live original ID. These facts discharge
   the retained-key premise of the installation proof.
4. For a successful write, [the structural trace](diff_live.rs) preserves
   each retained node's parent and fields, and every insertion survives.
   [Exact membership](diff_result.rs) follows in both directions. Each
   requested site has its assigned ID, parent, kind, attributes and text.
   Every live node corresponds to a request. The live map has no extra
   entries, while the permanent table can still contain hidden keys.
5. [Insertion indices](diff_indices.rs) strictly increase within each
   parent. [Later insertions](diff_insert.rs) cannot displace earlier
   insertions. The [retained siblings](diff_priority.rs) occur in the
   same relative order before and after the write. The [order proof](diff_order.rs)
   fills the remaining positions in order, establishing the requested
   index for every site, including roots. The empty batch also satisfies
   the membership, value and order guarantees.

The [first paragraph witness](diff_witness.rs) has no preconditions.
It starts with the empty document and an empty map, creates a projection,
then requests one paragraph with an arbitrary shared key. The generated
batch contains exactly one insertion. The update succeeds, publishes
the paragraph at local ID zero and advances the allocator to one. A
lookup through the public projection returns that ID. The empty paragraph
changes the tree without inserting any text.

A second witness, `fallback`, starts with an empty projection and kind
table. For any finite sequence of placements and a callback that rejects
every site, replay and repair produce just the reserved root. Applying
and publishing the generated edit succeeds and assigns local ID zero
to that empty paragraph. This exercises the width precondition and the
production write starting from replay.

The [width bound](diff_budget.rs) reserves the sum of the cursor widths
of the emitted sites after applying current text, including nodes that
stay in place. Hidden entries cost nothing. The sum must fit in
`usize` alone and when added to each initial text block's width.
The bound must hold for every traversal and sequence of values allowed
by the history and current text. Removal costs zero. The caller need not supply
a diff, a post-edit coverage condition or a bound on the generated batch
itself.

On an error returned by `update`, the current projection's nodes, roots,
next ID, permanent assignments and the active map are unchanged. Planning
stops at the first missing kind or unavailable fresh number. A missing
kind returns `UnrepresentableDocument` before allocation at that site.
A new key with no number left returns `NodeIdExhausted`. Neither error
starts a write. After planning, even a rejected batch has a complete
sequence of materialized values and proposed edits. For a compound
write, publication still depends on finishing the batch.

Open obligations include the [log, index and effect invariants](#from-the-committed-log-to-a-visible-traversal),
establishing the allocator position and width bound across
dependent writes, showing when the generated transaction must succeed,
and recovering the rest of the editor on failure.

### Structural changes and publication

A structural batch may interleave `InsertNode`, `RemoveNode` and
`ReplaceNodeText` in any order, including zero edits or a single write.
The sufficient [width bound](structural_width.rs) counts the cursor width
of every inserted node and the full Unicode scalar length of every proposed
replacement. It charges even hidden fields, invalid targets and rejected
batches. The sum must fit in `usize` alone and when added to each initial
live text block's width. Cuts and overwritten text give no credit. This bound is a proof hypothesis.
The runtime does not reserve that much memory or restrict valid documents
to this domain.

The [staged handler](../crates/stratalith-document/src/document/mutation.rs)
captures pending block removals before mutation. On success the
[insert and cut contracts](../crates/stratalith-document/src/document/offset.rs)
specify the exact new entry or deleted subtree, the sibling sequence,
unchanged entries, allocator and immediate cursor records. An insertion
requires valid placement and an available ID. Removal requires a live ID.
A [whole-field replacement](trace.rs) requires a live text, inline code or
code block node at that step. It changes only that field, preserving the
node ID, code language and all other attributes. The writer emits up to
two records for the middle between the longest common prefix and the
longest nonoverlapping common suffix. A field hidden from the cursor
walk emits none. The [width proof](structural_width.rs) finds the nearest
text block through the parent chain and bounds the remaining edits.

[Induction over prefixes](structural_batch.rs) proves these transitions
from the staged copy, maintaining a sound document, bounded pending log
indices and enough width for the unprocessed suffix. Failure identifies a
successful prefix followed by a disallowed step. Success reaches the last
state and returns the [finalized records](../crates/stratalith-document/src/document/removals.rs),
including deferred diffs and fallbacks. The pending buffer appends exactly
the text blocks in subtree preorder that have no earlier snapshot. The
[regression test](../crates/stratalith-document/tests/retired.rs) checks the
public change order, both endpoints and rollback when the last destination
is removed.

[Transaction dispatch](../crates/stratalith-document/src/transaction/dispatch.rs)
first rejects retired IDs. A preview runs the staging loop even for a
single replacement. Application of that single edit writes directly to
the live arena without a selection and to a private copy with a selection.
A failed direct write preserves the node map, root order and next ID.
Other failures retain the original document and any supplied selection.

In a projection, [allocation and binding](assigned_prefix.rs)
agree at every successful prefix. Each retained or restored ID consumes no
number. Each fresh ID increments the cursor once. A failed structural batch
keeps both the original tree and its assignments. Successful publication
keeps the historical assignments and covers every live ID whenever the
initial map did. An [executable proof witness](structural_example.rs)
starts with the empty constructor. It derives that the real application
path must insert the first paragraph and then remove it in a second
transaction. The final forest is empty and the next ID is one.

[Multiple batches](projection_trace.rs) start from any sound forest and
a stable, distinct shared key for each live ID. The proof invokes the
public `ProjectedDocument::new` and `apply` with `OperationId` keys. Each
request supplies a stable lookup for that batch, which can differ between
batches. The input may contain any edits. A successful reservation implies
that every edit is a node insertion, removal or whole-field replacement.
This implication supplies the writer's input condition. The trace retains
each public reply, including the exact error on reservation failure.
The width bound counts all proposed insertions and replacements across
the sequence. A single replacement uses the direct write contract and
leaves every binding intact, including on rejection.
Each prefix preserves document soundness, injectivity of the assignments
and coverage of every live node. Rejection preserves the document and
mapping and the next request still runs. On success the proof connects
the structural transition, final records and exact allocator increment.
For any two prefix lengths in order, every earlier binding survives, and
no other key can name its ID at the later revision. The harness records
only ghost states and calls production code for each transition.

### Atomic publication of dependent projections

The [staged trace](projection_trace.rs) starts with any consistent
`ProjectedDocument<OperationId>` and a well-formed ordered map. It can
contain bindings to hidden nodes. The [production stage](../crates/stratalith-document/src/transaction/projection.rs)
copies those bindings along with the tree and allocator. The proof calls
`ProjectionStage::apply` for each input through the first failure. It
checks the same transition and coverage properties as the individual
API at every attempted prefix, under the same lookup and cursor width
conditions. `view` exposes the current candidate read-only. A failed
application keeps earlier edits in that candidate. The caller passes
the first error back and invokes `discard`, leaving the owner exactly
unchanged. If every call succeeds, `commit` publishes the last candidate,
including all newly assigned keys. The proof covers an empty sequence too.

### Replica write path

The [production destination](../crates/stratalith-core/src/collaboration/tree/replica_write.rs)
chooses between a direct write and a private stage. `view` returns
the working projection. `write` constructs a transaction from the
actual edit vector and returns the projection's `ChangeSet` or error.
The [lookup closure](../crates/stratalith-core/src/collaboration/tree/binding_projection.rs)
is shared with initial seeding. Its stability and its exact mapping
follow from the valid bidirectional map.

`publish` opens the destination, invokes the callback once and uses
its result to commit or discard the candidate. A callback must accept
the opened destination and preserve its mode, the borrow of the owner
and, in compound mode, the original owner. The [single](write_trace.rs)
and [compound](compound_write.rs) traces discharge these obligations
for their respective callbacks. Both reuse the width budget, reservation
semantics and change records of the [public API trace](projection_trace.rs).

* Each independent request starts at the last published state and
  returns the actual result of one write. The trace starts with
  `NodeMap::project` and permits rejection followed by another request.
  After every prefix the tree and permanent assignments are consistent.
  A final lookup recovers every earlier assignment of the queried key.
* A dependent sequence starts from a consistent projection that can
  include hidden nodes. Each successful intermediate result is visible
  only to subsequent writes in the same private stage. The trace records
  the first failing step and stops there. Failure leaves the original
  projection exactly unchanged. Success publishes the final state once.
  The original assignments survive either outcome.

The traces accept well-formed proposed maps. They allow missing keys
and incompatible assignments and check reservation failures. Their
callbacks do not include replica log admission or log recovery.

The [editor](../crates/stratalith-core/src/engine/command.rs) uses a stage
for commands with multiple dependent patches, such as typing a list
marker. It defers [local history publication](#history-publication-for-staged-commands)
until all steps succeed. Single updates avoid copying the assignment table. In
this path a successful document write must be the last fallible action.
If a projection fails after log admission, the [replica](../crates/stratalith-core/src/collaboration/tree.rs)
rebuilds its indexes by replaying the previously admitted records in
admission order in the same session. It keeps the prior live map and
the projection keeps the original permanent assignments. This recovery
takes time proportional to the work of replaying the old log and requires
memory for an additional replica. It does not run on success.

Verus checks the [shared node number](../crates/stratalith-core/src/collaboration/tree/builtin.rs)
before increment and narrowing. For indices below `u32::MAX` the key
retains the writer and sequence and has exactly the index plus one as
its nonzero operation number. Larger indices return `None`. Construction
now reports failure if the initial patch or the key mapping is rejected.
The calls that produce these patches, their IDs and their positions are
outside the staged trace proof. In particular, the prefix replay must be
shown to succeed and recover all effects, heads, relocations and visible
identities. The [replica tests](../crates/stratalith-core/src/collaboration/tree/undo_tests.rs)
limit the supply of fresh IDs, compare the rejected state and retry the
same operation. [Command tests](../crates/stratalith-core/src/engine/command.rs)
exhaust node IDs during list conversion after a successful input step.
One checks continued availability of Redo. Another checks that the
typing group stays open, then retries at exactly 500 ms. The trigger
space joins the marker's group and the conversion has its own group.

### Positions across structural transactions

The [endpoint proof](structural_positions.rs) starts from any valid
block position in the original document. It derives the arithmetic and
mapping preconditions of the production commit from the actual records.

1. [Immediate changes](node_delta.rs) use the containing block's cursor
   walk to establish the exact width and the insertion or deletion
   interval. For a field replacement the proof uses the writer's exact
   records and its mapping of every valid position. A hidden subtree contributes no edit to its block's visible
   text. Every emitted deletion has an ordered, representable range,
   including deletions in blocks other than the one being tracked.
2. [First capture](node_capture.rs) relates the subtree cut to the pending
   snapshots. Until a position's block is removed, the current log maps it
   into that live block. At the first cut the log length becomes a cutoff,
   and the mapped offset fits the captured rendering. Repeated cuts keep
   that cutoff and rendering. A replacement between removal and
   reinsertion can edit another block without redirecting the saved
   position. A replacement after reinsertion can overwrite provisional
   text without committing an intermediate cursor movement.
3. [Filtering](pruned_log.rs) gives the same mapped position as processing
   the original log up to the cutoff. Later changes to other blocks leave
   that position alone. [Finalization](deferred_log.rs) then applies the
   diff from the saved rendering to the final text for a restored block.
   All writes to that block before its first cut remain in the log.
   These rules cover a contiguous run of the three edits. Any other edit
   or the end of the transaction finalizes the pending removals.
   A block still absent as a text destination maps to offset zero in the
   first text block in the final document’s preorder, including a newly
   inserted one. [Completeness](destination.rs)
   proves that the search fails exactly when no such block exists.
4. The [public mapping methods](../crates/stratalith-document/src/transaction/mapping.rs)
   map a saved range and its two endpoints consistently after a successful
   preview. Both affinities are preserved. With no destination, a single
   position reports its original block ID and the range reports the
   anchor's ID. An untracked transaction may commit a blockless tree.
   A tracked one then fails and preserves both inputs. An invalid initial
   selection also leaves both inputs intact.

The [execution proof](structural_run.rs) collects each edit vector and
calls `Transaction::apply` on an arbitrary finite sequence of these
batches, including empty and rejected batches. It requires an initially
sound document, a valid directional selection and the width bound across
all requests. At the empty prefix and after each request, the production [coordinate
conversions](resolve_pair.rs) resolve the current anchor and focus.
For any two prefix lengths in order, concatenate only the successful
change sets between them. Applying that sequence to any earlier in-bounds
position preserves affinity and ends in bounds. Applied to either
selection endpoint it produces the corresponding later endpoint. The
allocator cannot go backwards and any previously issued number already
absent at the earlier prefix is still absent. This last property is for
ordinary transactions. A projection can restore an original binding.

The [retry witness](structural_example.rs) starts with no input premises
on the document. A tracked deletion of the sole paragraph must fail. After
an insertion of a second paragraph the same deletion must succeed, with
both endpoints at the new paragraph's start for either selection direction
and either affinity at each endpoint. A second witness removes the sole
empty paragraph, reuses its ID for an empty code block and writes any one
Unicode scalar. It derives success, the exact stored scalar, one insertion
record, and offsets zero upstream and one downstream.

[Public regressions](../crates/stratalith-document/tests/retired.rs)
cover an unrelated write while a block is absent, a provisional value
overwritten after restoration, and a subsequent invalid write that rolls
back the entire move.

The [rejection proof](projection.rs) and both [projection traces](projection_trace.rs)
call `Transaction::new` for each attempted batch and prove that `tx.input()`
equals the original sequence before passing it to `ProjectedDocument::apply`
or `ProjectionStage::apply`. The projection contracts specify the exact
error variant for reservation failures.

**Remaining obligations.** The general command fallback is outside the
driver. For failures after reservation, the caller still needs the precise
error from each staged or direct write. The shared conversions are verified
separately. Combining cuts or insertions with commands outside these three
variants in the same batch remains open.

The [replica](../crates/stratalith-core/src/collaboration/tree.rs) must
establish that its initial registration requests are consistent, cover
the tree and identify the intended nodes. At subsequent writes it must
derive the width bounds and provenance of restored keys. It must
connect the input assumptions of the [live map proof](#updating-the-live-map)
to the history traversal and rollback of all editor state.
Seeding and reconstruction errors, resource limits in full commands
and atomicity from log admission through recovery or tree publication
remain open. The [public transaction tests](../crates/stratalith-document/tests/retired.rs)
exercise these checks, including reservation error priority and a subtree
move followed by replacement through the projection. [Editor tests](../crates/stratalith-core/src/engine.rs)
cover Undo, intervening input and remote Redo, including a first leaf
received while its parent is hidden. The replica reserves that shared
identity upon admission even before it receives a local number. This
behavior still needs a proof for arbitrary concurrent updates.

The [native collaboration trace](../crates/stratalith-core/tests/wasm_projection.rs)
and [two WASM instances](wasm_projection.mjs) run the same sequence with
a hidden paragraph, an out-of-order Undo, a retry, duplicate deliveries,
intervening Unicode text and Redo. Each step compares the result or error,
the complete draft including both endpoints and affinities, and all log
entries as bytes. The WASM checks include the local dispatch interval and
the empty entry at the end of the log. This finite regression runs with
the sync feature in CI. Platform equivalence for arbitrary traces remains
open.

## How the draft proof connects

[Storage limits](restore_model.rs) require a sound forest, at most
`u32::MAX` live nodes, root and child counts fitting u32, and UTF-8 field
lengths strictly below the absence marker. No Markdown rendering, ID
allocation order, successful write, or successful parse appears in this
predicate. The empty forest is included in the tree theorem. The selection
theorem additionally needs two valid text positions, which an empty forest
does not contain.

1. [Enumeration](restore_route.rs) constructs a preorder table of original
   IDs and a byte description by induction on the number of unvisited nodes.
   [Pending slots](restore_frontier.rs) describe each sibling list’s remaining
   suffix. [Coverage](restore_cover.rs) uses the parent ranking to exclude
   unreachable IDs. The proof-only tables consume no space in the editor.
2. [Stack order](restore_walk.rs) relates those positions to the real
   last-in-first-out traversal. [Writer induction](restore_save.rs) proves
   that the bytes already emitted followed by the specified remainder equal
   the full prefixed stream. The actual decoder uses one frame per open
   sibling list, even for a forged count of `u32::MAX`.
3. [Reader induction](restore.rs) uses [placement](restore_placement.rs)
   and [prefix preservation](restore_advance.rs) to rule out missing records
   and placement failures on those bytes. [Sibling order](restore_order.rs)
   and [reindexing](restore_reindex.rs) connect the new IDs to the original
   forest. [Concrete witnesses](restore_witness.rs) construct the empty tree,
   an empty paragraph and a paragraph containing any Unicode scalar.
   These show the domain has members, without requiring a successful
   heap reservation.
4. [Ordinal lookup](../crates/stratalith-document/src/document/ordinal.rs)
   counts every block in preorder, including containers, and skips inline
   nodes. [Search](restore_lookup.rs) and [rank](restore_rank.rs) identify the
   original and restored blocks. The ordinal contracts are conditional
   on the preorder description. Enumeration establishes it at save time,
   and reindexing establishes it for the restored document.
   [Paired cursor traversals](restore_width.rs)
   give equal widths, including when an image hides its children. The
   [selection proof](restore_selection.rs) composes both lookups, the
   [header](../crates/stratalith-core/src/engine/snapshot_header.rs), the
   tree codec and `BlockSpan::validate`.

5. [Paired projections](restore_sites.rs) preserve the full ordered list
   of cursor sites, their starts and widths under the tree bijection.
   [First-match preservation](resolve_correspond.rs) gives corresponding
   nodes and equal node-relative offsets, including the fallback cases.
   The proof calls the public position APIs on both trees for each
   endpoint, preserving the order of anchor and focus.
6. [Endpoint ordering](restore_span_order.rs) relates both preorder walks
   to the same tree bijection. Calling `ordered_endpoints` on each side
   gives corresponding starts and ends, with the same endpoint first.
   [Existence and uniqueness](preorder.rs) of the traversal itself holds
   for every sound forest, including the empty forest, independently of
   the storage format.

### Saving a structural prefix

The [checkpoint proof](structural_checkpoint.rs) starts with a sound tree,
a valid directional selection and any finite sequence of tracked batches
mixing `InsertNode`, `RemoveNode` and `ReplaceNodeText`. It chooses a prefix length
from zero through the full length, runs the [transaction loop](structural_run.rs)
on precisely that prefix, and passes the resulting document and selection
to the [draft round trip](restore_selection.rs). The proof derives the
codec's preconditions from three input bounds.

- The initial tree is [storable](restore_model.rs). Every proposed
  insertion has encodable attributes. Every proposed replacement has a
  UTF-8 length strictly below `u32::MAX`. Both checks include edits that
  will be overwritten, removed or rejected.
- The initial live count plus the number of proposed insertions fits
  `u32`. [Node counts](structural_storage.rs) bound root and child counts
  because each sibling list contains distinct live nodes. The calculation
  charges even moves and rejected insertions and takes no credit for cuts.
- The sum of inserted node widths in cursor units and full replacement
  lengths in scalars fits `u32` alone and when added to the width of each
  initial text block. The [offset proof](structural_header.rs)
  reserves `usize::MAX - u32::MAX` in the existing width invariant. This
  leaves the same header limit on 32-bit and 64-bit targets.

These are sufficient conditions for the whole sequence. They do not
restrict which states the editor accepts or change the storage domain
of an individual draft. A failed transaction leaves the chosen revision
unchanged. After successful encoding, the restored tree and both endpoints
correspond under one bijection of live IDs. The proof permits an output
size or reservation error. Other allocations, stack limits and a guarantee
of successful output given sufficient resources remain outside this theorem.

A [public API regression](../crates/stratalith-core/tests/snapshot.rs)
checks snapshots after a failed deletion, reinsertion of a paragraph with
provisional text, a replacement in the same batch, a lone replacement
and a retry that moves both endpoints to the remaining empty paragraph.
Replacing a noneditable block or a deleted leaf must leave the saved
bytes unchanged. The regression checks tree contents,
reindexed positions and the bytes after reopening at each step. Session
initialization and owned handles are still outside the theorem.

## From block positions to local anchors

For a sound tree and a block whose width fits `usize`, the
[selection rule](resolve_choice.rs) scans the mathematical list of
exposed leaves in document order. A leaf starting at `a` and ending at
`b` accepts `a <= offset < b`, plus equality at `b` for upstream.
Choose the **first** accepting leaf. In particular, a leading empty leaf
can win upstream. Downstream skips it. At the end with no match, choose
the end of the last leaf even if it is empty. A block with no leaves
supplies its own offset zero. The rule has a unique result.

[Scan invariants](resolve_scan.rs) connect this rule to the production
stack walk. [Parent paths](resolve_path.rs) establish the nearest text
block of each pending node. [Pending lookups](resolve_lookup.rs) track
every unseen node's start. The live node count bounds the remaining
steps, including visits to containers, and the block width bounds each
addition. The [inverse call](resolve_pair.rs) returns a node start with
downstream affinity. The original affinity remains part of the input
coordinate. The inverse recovers its scalar offset even at a shared
boundary. A hidden image descendant has no node start in this walk.

The [shape lemma](resolve_kind.rs) limits a non-leaf result to its own
zero-width block. For text, [visible lookup](anchor_visible.rs) derives
unique run keys and the width of every cached row from the run forest and
the current index invariant. The width is zero for a hidden run and its
full scalar length otherwise. Given an in-range index, `roundtrip` calls
`visible_at` and `by_id`. The latter passes the ID directly to
[`range_lookup::find`](../crates/stratalith-replica/src/text/range_lookup.rs)
and recovers the one-unit range beginning at that index.

The [local composition](anchor_pair.rs) starts with a sound document and
an in-bounds position. Given a valid `NodeMap` covering that document,
both the block and the node selected by the cursor walk have shared
keys. `anchor_keys` obtains them and `Anchor::bind` records the block and
target. `local_id` recovers the original IDs for both character and
boundary targets. Interior character anchors use the preceding scalar
upstream and the following scalar downstream. The two outer edges, empty
text, empty blocks and one-unit objects recover the offset without
accessing a nonexistent character. The resulting position retains its
affinity. The `projected` harness first calls `NodeMap::project` to
establish coverage or return `UnrepresentableDocument`. The supplied run
forest and cached order must be valid, with matching visible width for
the selected replicated field.

The production [capture helper](../crates/stratalith-core/src/collaboration/tree/anchors/capture.rs)
resolves the block position and looks up the replica by the selected
node's shared key. It requires a sound document, an in-bounds position,
a valid covering ID map and a valid table of ready text replicas. For
text, inline code and code blocks, the selected field's scalar width must
agree with the visible ID count, treating an absent replica as width zero.
The [constructor](../crates/stratalith-core/src/collaboration/tree/anchors/endpoint.rs)
binds the shared block and node keys. For nonempty replicated text the
proof identifies the scalar returned by `element_at`, its side and the
outer-edge flag. Other targets carry a boundary side.

The production [direct reader](../crates/stratalith-core/src/collaboration/tree/anchors/direct.rs)
requires a sound tree, a valid ID map, ready text replicas and a witness
for `located`. A live text block boundary resolves to zero or the
[block width](../crates/stratalith-document/src/document/text_block.rs).
A character target must name a visible scalar in a mapped text field with
a measurable start in the document. The reader adds the field's start to
the appropriate end of the scalar range, or to zero or the visible length
for an edge target. The resulting block and offset agree with every such
witness. This contract leaves misses and general fallback behavior open.

## Session selection and local history

[Capture and resolution](../crates/stratalith-core/src/engine/selection.rs)
attach the session and affinity to each endpoint, in anchor and focus order.
Equal endpoints share a single lookup. The lookup callbacks supply anchors
or block coordinates. Resolution succeeds exactly when both handles belong
to this session. Tracking an unchanged valid span reuses its original handle.
For another span the caller must supply a checkable document and be able to
bind the endpoints if validation succeeds. The public view still has to
discharge these callback and current-position conditions.

[Selection changes](selection_history.rs) compose the actual `install`
used by `EditorEngine::set_selection`. At each prefix the result is the
last owned request or the initial selection if none was accepted. Foreign
endpoints leave selection and history untouched. An accepted move closes
the typing group, even if a later move returns to the original position.
Every prefix retains the group sequence and both undo and redo targets.

The [local history trace](history_trace.rs) covers any finite interleaving
of these requests, local edit publications, newly applied remote updates,
Undo and Redo. The trace records history, selection, clock and the result
of each helper call. It distinguishes a successful replay, a missing
target and a failure. It omits the error payload and the operation slice
returned by `EditorEngine::execute`. Its invariant requires an owned selection, a valid history boundary, nonempty
groups with owned endpoints, and [strictly increasing operation times](history_ids.rs)
through all groups, including the redo suffix. The clock bounds all these
times. The initial case uses the production empty history and zero clock,
then observes a seed timestamp. A nonempty starting history must satisfy
the same invariant. For an input of length `n`, each starting vector length
plus `n` must fit in `usize`. Each step consumes at most one unit of this
headroom. This is a length bound, with allocation success still required.

- [Recording](../crates/stratalith-core/src/engine/edit_group.rs) extends an
  open group only when the dispatch selection equals its last selection and
  both typing timestamps exist with a nonnegative gap of at most 500 ms.
  The contract uses nanoseconds. It preserves the first selection, appends
  the operation ID, and updates the final selection and time. Otherwise the
  applied prefix gains a new group and the redo suffix is discarded.
  A newly applied remote operation closes the group, installs the supplied
  selection and observes its timestamp without adding a local group.
- [ID reservation](../crates/stratalith-core/src/engine/issue.rs) returns
  distinct consecutive IDs for the requested writer, starting one past
  the [clock](../crates/stratalith-crdt/src/lamport_clock.rs). If the
  entire range does not fit in `u64`, the clock stays unchanged and no
  IDs are returned. Zero requests succeed even at exhaustion. The
  command's `for_steps` takes the actual step slice. Success gives
  exactly one ID per step. At zero-based index `i` its sequence is
  `clock.time() + 1 + i` and its operation number is zero. The clock
  only advances later when the command commits.
- [Replay](../crates/stratalith-core/src/engine/replay.rs) chooses the last
  applied group or first redo group and supplies its complete ordered IDs,
  the next writer ID and the undo flag to the update callback. A missing
  target returns `Ok(false)` even at clock exhaustion. Exhaustion with a
  target and a rejected update both return errors. All three paths leave
  local history, selection and clock equal to their starting values.
  Success moves the boundary once, closes the group, restores the relevant
  saved selection and advances the clock.
- [One edit followed by Undo and Redo](history_cycle.rs) composes these
  calls with three remaining timestamps and callbacks that accept the
  predicted IDs. Undo restores the group's initial dispatch selection.
  Redo restores its final selection and the recorded history with the
  group closed. A witness starts empty and extends an existing group at
  exactly 500 ms. This cycle alone requires ownership and history shape.
  The mixed trace supplies the separate ID ordering and clock invariant.
  [Local group laws](local_groups.rs) also cover failed
  callbacks, retries and branching from an undone state.

The mixed trace uses one writer and a copyable callback callable on any
nonempty target vector and valid new operation ID. Its result distinguishes
success and failure. The production replay contract also permits a one-shot
callback over mutable state and retains the exact error. The
[history API](../crates/stratalith-history/src/undo.rs) specifies the
callback's before and after states even when it fails. The callback owns
any changes it makes. A missing target or exhausted clock skips it entirely.
The mixed trace requires session-owned dispatch and result selections for
edits and an owned selection for remote publication.

### History publication for staged commands

The [editor command path](../crates/stratalith-core/src/engine/command.rs)
passes the final slice of `EditStep` previews to
[`submission::submit`](../crates/stratalith-core/src/engine/submission.rs)
after any shortcut expansion. A preview holds the proposed tree and
block coordinates. A successful write supplies a selection handle for
history. The local state in this proof consists of the whole undo
history, current selection handle and logical clock.

1. An empty slice succeeds without a write. If the [reservation](../crates/stratalith-core/src/engine/issue.rs)
   cannot fit all steps, submission returns the supplied exhaustion
   error (`ClockExhausted` in the editor) before writing. Both paths
   preserve the local state. Otherwise submission calls the transaction
   once with the steps, consecutive IDs, a flag equal to
   `steps.len() > 1` and an empty private record vector. The callback
   contract requires exactly one record per step on success, with the
   corresponding ID and optional typing time in nanoseconds.
2. [`step_batch::apply`](../crates/stratalith-core/src/engine/step_batch.rs)
   establishes this correspondence for equal-length step and ID slices,
   initially empty records and a writer callable after every possible
   successful prefix. The first call has no preceding preview. Each
   subsequent call receives the preceding step's document and the keys
   returned for it. Each successful call contributes its selection to
   the record. The loop stops at the first failure, retaining just the
   successful prefix privately. Its contract tracks the writer state
   through the failing call, which may itself change that state. It
   propagates the exact error.
3. [`publication::finish`](../crates/stratalith-core/src/engine/publication.rs)
   returns the exact transaction result. On error it ignores every
   private record and preserves all three local fields, including any
   open typing group and redo branch. On success it calls
   [`edit_group::record`](../crates/stratalith-core/src/engine/edit_group.rs)
   in order. The first record uses the host dispatch as its starting
   selection, which may differ from the stored selection. Each later
   record starts at the preceding result. Every prefix follows the
   grouping rule, installs the result handle and observes the record's
   sequence number.

For a nonempty reservation that fits, submission requires a valid
history, a callable transaction satisfying the success contract, and
the [length budget](history_trace.rs). Adding the step count to the
number of groups and separately to each existing group's operation
count must fit `usize`. The proof derives room for each call to
`record` from this bound. Allocation success is still required.
Given the initial [session and ID invariant](publication_order.rs)
and session ownership of the dispatch and all returned selections,
every successful publication prefix preserves that invariant. After
`i` records the clock reads its original value plus `i`. Ownership
alone does not establish where a handle resolves on the edited tree.

The editor callback runs `Replica::transact` and `write_steps`.
The proof of the generic loops leaves their concrete composition open.
The caller must establish the transaction and per-step callback
contracts, patch preparation against each preceding preview, key
agreement, application and capture of the actual selection. Proving
recovery of the log, tree, indexes and assignments on failure requires
connecting the [replica write path](#replica-write-path) to this
callback. Direct text splices use a [separate path](#direct-patch-preparation-and-history).

#### Undo and Redo of a conversion

The [two-step harness](conversion_batch.rs) calls the production
submission, step loop and history publication helpers. It starts with
a valid history, room for two records and two logical timestamps, and
two supplied steps with an untimed second step. The first response is
a supplied intermediate selection. The second is either a supplied
converted selection or an error. The writer uses the presence of a
preceding preview to choose the response. An error leaves exactly one
private record and preserves the entire local state.

With four available timestamps the [successful cycle](conversion_cycle.rs)
checks publication and two [replay](../crates/stratalith-core/src/engine/replay.rs)
requests. The first record may extend an open typing group, retaining
its original before handle. Otherwise it starts a group at the dispatch
and drops any redo branch. The conversion always gets a separate group
containing only the second ID. Undo and Redo target just that ID with
opposite flags and the next two timestamps. Undo restores the intermediate
handle and the boundary after the first record. Redo restores the
converted handle and the post-conversion boundary with grouping closed.
The clock advances by four. Ordered starting histories remain ordered.

These acknowledgements check the exact requests. The conversion
proof does not derive the steps from a shortcut, produce the handles
from the trees, or prove replica acceptance or document restoration.
An [engine regression](../crates/stratalith-core/src/engine.rs) exercises
a heading shortcut with a backward host range different from the current
selection. It checks redo invalidation, both undo targets, the literal
caret, the restored host range and the two replayed drafts.

## Selective undo across the document log and text nodes

The [production transition](../crates/stratalith-core/src/collaboration/tree/selective.rs)
runs on the document operation log, the structural undo registers and the
map of per-node text replicas. The Document Tree remains the authoritative
editing state. The proof here stops before projecting these replica changes
back onto that tree.

The [starting relation](document_effects.rs) requires a [two-way index](document_log.rs)
between IDs and document records. Each structural register holds the
[greatest write](document_winners.rs) targeting that patch, ordered by
sequence and then operation ID. Each node satisfies the [text log, forest
and cache invariant](undo_live.rs). Every ID in a node log occurs in the
document log. Every patch that edits a node's text has an entry there.
For each such patch, [alignment](document_flags.rs) requires the document
and node to agree on the winning timestamp and value. The production empty
constructor establishes these conditions.

1. The log compares a repeated ID before invoking the callback. Matching
   an undo record requires identical dependency and target lists, including
   order and repetitions, and the same flag. An exact retry returns
   `Duplicate`. Conflicting reuse returns an error. Both preserve the full
   input state of this transition.
2. For fresh IDs, [header validation](../crates/stratalith-core/src/collaboration/tree/dependencies.rs)
   checks the operation number, sequence and dependencies. The
   [target scan](../crates/stratalith-core/src/collaboration/tree/targets.rs)
   requires earlier patch records. The contract specifies the first
   failing reference and the precedence of missing and conflicting IDs.
   All checks finish before any register changes.
3. The [register update](../crates/stratalith-core/src/collaboration/tree/membership.rs)
   keeps the greatest write for each target. A standard `BTreeSet` collects
   the affected node IDs using their verified ordering. Each insertion
   costs logarithmic time in the number of distinct nodes. The
   [propagation loop](../crates/stratalith-core/src/collaboration/tree/propagate.rs)
   sends the complete target list once to each affected node and leaves
   every other node unchanged. Freshness in each node follows from log
   inclusion. The [text entry point](../crates/stratalith-replica/src/text/replica.rs)
   appends the record and rebuilds the visible index. The document log
   appends one record after all updates succeed.

[Induction on deliveries](document_trace.rs) allows missing dependencies,
conflicts, repeated targets, retries, and concurrent or late writes.
Each prefix preserves the starting relation and the set of nodes affected
by each patch. Two prefixes agree on the winning writes when the sets of
committed writes per target agree. A node reflects that winner wherever
both logs record a text change to the node by the target patch. To use
this result for synchronization, replicas need common patches, consistent
IDs and eventual delivery of the same accepted writes. A failed early
delivery may require a retry after its dependencies arrive.

The [delivery proof](document_delivery.rs) characterizes the writes in
each log prefix by its starting log and precisely the requests that
returned `Applied`. It excludes errors and duplicates. The
[convergence proof](document_convergence.rs) uses a common starting
state with the relation above and provenance of every inserted run and
deletion mark. All prefixes retain the same run forests and provenance.
Equality of the accepted writes implies equal register winners, visible
scalar IDs, Unicode strings and cached renderings for every text node.

[Ordered delivery](document_causal.rs) and [agreement](document_network.rs)
derive this result from the input sequences. Both replicas start from the
same state and receive the same set of selective undo and redo records,
possibly with different orders and repetition counts. The conditions are
as follows.

* Every new ID has operation number zero, a positive sequence and no
  entry in the starting log. Repeated IDs must have identical payloads,
  including the order of dependencies and targets.
* Targets are patches present at the start with strictly smaller sequences.
  Each dependency has a strictly smaller sequence and belongs to the
  starting log or an earlier delivery in the same sequence.
* Each sequence is consumed in full. Under these conditions the first
  occurrence of each ID returns `Applied` and every repeat returns
  `Duplicate`. Equal input sets suffice for equal final observations.

These statements concern selective updates to existing patches. The
[first insertion](#first-insertion-undo-and-redo) below also has a
tree observation at every prefix. General delivery interleaved with
new insertions and structural changes remains open.

The [replay attempt](document_cycle.rs) instantiates the mutable history
callback with the document log and per-node effects. It uses the production
operation constructor and log transition with the supplied dependencies.
A missing group, exhausted clock or rejected record preserves the complete
history, saved selection, clock, log and effects together. The result
retains the first replica error and distinguishes it from exhaustion.
Each successful replay closes the group while moving the boundary.
The general callback API leaves rollback of user state to its caller.

[Local issuance](document_local.rs) connects the replay clock to admission.
The clock bounds all committed sequences, the selected group references
logged patches, and the supplied dependencies are known at each step. The
next ID is then fresh and its flag wins even over prior remote writes.
The [group cycle](document_cycle.rs) calls production replay, operation
construction and selective application. It starts at the saved final
selection of a nonempty, active group with two timestamps available.
Undo restores the initial selection and marks the group's patches
inactive. Immediate Redo restores the final selection, closes grouping,
returns the boundary to its starting position and restores every active
flag. Both new records remain in the log.

[Visible restoration](document_render.rs) further requires each insertion
and deletion mark to originate in a patch editing that node. The ordered
visible character IDs, Unicode scalars and cached rendering agree after
the cycle. A [witness](document_seed.rs) starts with empty logs and history,
records a placement, and exercises the two commands with distinct saved
affinities. It verifies admission of the header and log record directly.

### Writer heads and outgoing dependencies

The [production table](../crates/stratalith-core/src/collaboration/tree/heads.rs)
stores one operation ID per [writer](../crates/stratalith-core/src/collaboration/tree/writer.rs).
The [log invariant](head_log.rs) requires every table entry to occur
in the document log. Every log entry must have a head for its writer
at least as large in sequence number, breaking ties by operation number.
The empty table satisfies this for the empty log. Recording an appended
operation preserves the invariant, including when an older ID arrives.

[Delivery](head_delivery.rs) combines this with the two-way document
index and a selective update step. Both `Applied` and `Duplicate` call
`heads::record`. The duplicate case uses the index to find the original
entry, so the table's key-value mapping stays unchanged. An error leaves
the entire table untouched. Given the invariant, `heads::dependencies`
returns exactly the maximum ID of every writer in the log, once each,
in lexicographic order of the 16 writer bytes. This describes the
dependencies a replica can issue. Incoming operations can supply other
dependency lists subject to the header checks.

### First text child in a nested block

[`leaf_run::stage`](leaf_run.rs) starts from a sound document with a
childless paragraph or heading, at the root or at any valid depth. The
allocator must have a fresh ID. The nonempty input's scalar length and
that length plus the current width of **each** live text block must fit
`usize`. This conservative [batch bound](structural_width.rs) also
covers blocks other than the target. For any valid span within the
chosen block the [boundary proof](leaf_positions.rs) derives offset
zero at both endpoints. Their affinities may differ.

* [Input planning](first_preview.rs) establishes the target bounds and
  calls [`plan`](../crates/stratalith-core/src/engine/command/input.rs)
  for either intent. Both ordered endpoints equal the focus. A collapsed
  target disables link conversion for either URL classification. Typing
  is enabled exactly when the dispatch span equals the target. The
  shortcut flag reports the presence of a trigger character.
* [`text_step::prepare`](../crates/stratalith-core/src/engine/command/text_step.rs)
  calls the [edit builder](../crates/stratalith-core/src/engine/command/empty_text.rs),
  `Transaction::new` and `stage_nodes`. The [preview proof](leaf_preview.rs)
  derives the batch and ID preconditions. The [tree effect](leaf_effect.rs)
  adds exactly one child with the next ID and the original string. The
  allocator advances once. All old IDs, kinds, parents and root order
  survive. Only the target's child list changes among old nodes.
* The sole record inserts the input's scalar length at offset zero.
  The resulting vector contains a single `EditStep` with an upstream
  caret at the new end, no splice and [suffix coordinates](../crates/stratalith-core/src/engine/command/replacement.rs)
  from the old focus to that caret. It carries the supplied optional
  time in nanoseconds when typing is enabled and `None` otherwise.
  [`for_steps`](../crates/stratalith-core/src/engine/issue.rs) reserves
  against this vector's actual length. The reservation is absent
  exactly when the clock reads `u64::MAX`. Otherwise the single ID
  uses the chosen writer, next logical timestamp and operation number
  zero. Both cases produce the preview and observer mapping.
* [Observer transport](leaf_positions.rs) calls `ChangeSet::map_selection`
  on any valid span in the source, including a span crossing blocks.
  Each downstream endpoint in the target follows the inserted text.
  Upstream endpoints and endpoints in other blocks stay put. Both
  endpoints retain their own block and affinity and are valid in the
  preview. The command's own caret is computed independently.

The observer mapping and single-step reservation describe the plain
insertion prefix even when a shortcut is triggered. The
[command](../crates/stratalith-core/src/engine/command.rs) can append
a second step for a shortcut. [Submission](#history-publication-for-staged-commands)
reserves against the final vector, which can exhaust the clock even
when the first ID fits. Publication of arbitrary trees and the effects
of shortcut conversion remain open.

### First insertion, Undo and Redo

The [first insertion](first_insert.rs) starts with the [initial
projection](rebuild_initial.rs) of a single empty paragraph, empty
operation log, text map, undo registers, known-node set and writer
table, and a fresh clock. The input is a Rust string of 1 to 2^32
Unicode scalars. Its byte length bounds the scalar count by the target's
`usize`. The concrete instance `猫🌱` discharges the length condition.

* [Initial bounds](first_preview.rs) discharge the fresh ID and width
  requirements of the [first-child proof](leaf_run.rs). The current
  span serves as dispatch, target and observer. The resulting step has
  `NodeId(1)` under `NodeId(0)`, the computed upstream caret and the
  supplied optional typing time. The same change record witnesses
  the initial paragraph's exact insertion.
* [Reservation](../crates/stratalith-core/src/engine/issue.rs) supplies
  sequence 1 and operation number 0 for the chosen writer. The
  [production patch builder](../crates/stratalith-core/src/collaboration/tree/initial_patch.rs)
  reads the old tree, preview, bindings and suffix. Both suffix blocks
  match the sole root, and the old paragraph contains no text to move.
  The fast path needs no copied runs. It binds the paragraph
  and its new child to `ROOT_PARAGRAPH` and `FIRST_TEXT`, calls
  `TextReplica::prepare_replace(0..0, body)` and constructs a patch
  with no dependencies. The three edits place the child, assign the
  empty text kind and insert its scalars. The resulting operation goes
  directly to [admission](../crates/stratalith-core/src/collaboration/tree/patch.rs).
* [Patch validation](../crates/stratalith-core/src/collaboration/tree/patch_check.rs)
  follows header validation and checks built-in references, placement,
  kind and text payload. A `BTreeSet` tracks duplicate text
  edits in logarithmic time per distinct node. The proof shows that
  lookup of other identities, relocation checks and existing-text
  callbacks cannot be reached for this input. It imposes no contract
  on their results.
* [Text publication](../crates/stratalith-core/src/collaboration/tree/patch_text.rs)
  permits one nonempty insertion anywhere among structural edits into
  an initially empty text map. It publishes a new replica after the
  first operation succeeds. The [first record](../crates/stratalith-replica/src/text/first.rs)
  starts from the actual default constructor and uses the production
  validation, incremental append, clone and [log commit](first_history.rs).
  A [chain of runs](first_run.rs) contains exactly the input, in chunks
  of at most 1,024 scalars. Scalar `i` has the insertion's ID and index
  `i` across all chunk boundaries.
* The [logged patch](first_patch.rs) and [node record](first_publish.rs)
  establish index agreement, the origin of every scalar, alignment of
  the registers, freshness for subsequent replay and the active flag.
  [Recording and replaying](first_replay.rs) the single group uses the
  preceding operation as the only dependency each time. Undo restores
  the supplied initial selection and hides every inserted scalar.
  Redo restores the supplied final selection and the original ordered
  IDs and scalars. The public text reader, cached rendering and the
  [forest observation](first_cycle.rs) agree. The log grows from one
  record to two and then three.

[Arbitrary selective deliveries](first_delivery.rs) start with that
same first patch. At every prefix the input and the replies determine
the display. Find the greatest timestamp and operation ID among applied
writes to the insertion. An undo winner yields empty text and no visible
IDs. A redo winner or no winner yields the original scalars with their
original IDs. This also covers conflicts, retries and missing dependencies
without requiring the ordered delivery conditions. The production public
text reader returns that result at the end of the sequence.

[The first patch](first_insert.rs) also retains its placement, kind
and text through the actual log copy. [Index membership](first_index.rs)
stays exact at every prefix. The placement preserves the
[seed layout](first_layout.rs), even while inactive. This supplies the
[replay contract](first_projection.rs) for each revision. The root
always survives, no repair is needed and the only possible child is
the original text with its complete body.

[Refreshing a fresh projection](first_refresh.rs) calls the same
`History::update` as the replica on the final state of any such sequence,
including the empty sequence. The proof derives the width bound from the
original UTF-8 string and takes fresh IDs from the initial paragraph
projection. If visible, the [generated diff](first_diff.rs) keeps
`NodeId(0)` and requests exactly one insertion. The
[published document](first_applied.rs) contains that paragraph with
one text child at `NodeId(1)`. The live and permanent IDs agree. The
change log records one insertion of the input scalar length at offset
zero. If hidden, the [empty diff](first_diff.rs) keeps the original
empty paragraph and leaves the leaf unbound.

[Successive refreshes](first_chain.rs) use a single mutable projection,
starting by publishing the first insertion. A verification harness calls
the production selective apply and structural write for each delivery.
The trace relates every published tree to the greatest accepted write
at that prefix, including when a delivery is rejected or duplicated.
[Each step](first_steps.rs) preserves the original root, the paragraph
and leaf assignments, and the correspondence of the live map. The
following cases cover every pair of consecutive visibility states.

* A [cut](first_cut.rs) removes only the text child, records deletion
  of its full scalar range and keeps its permanent ID for the same key.
* A [restoration](first_applied.rs) reinserts the same text at the same
  position with that ID. It consumes no new ID. The insertion change
  covers exactly the restored text.
* If visibility stays the same, the plan is empty and the result is
  `Ok(None)`. The tree and permanent assignments stay unchanged.

Starting from the initial patch's [writer head](first_group.rs), the
same trace records a [head table](head_delivery.rs) for every prefix.
The table agrees with the log at that prefix, including after retries
and failures. The final dependency vector is computed from the last
table and characterized against the final log. This trace permits
several writers issuing `SetUndone` records. It leaves the receiving
editor's local clock, history and next command outside the result.

The successive proof requires twice the scalar length to fit in
`usize` because the general width bound includes retained sites. This
additional bound is unnecessary when rebuilding from the initial
paragraph. Both results start with the first text patch generated
from the staged insertion at a downstream caret.

For an arbitrary valid block span after the insertion, the successive
proof also tracks the result of the public `ChangeSet::map_selection`
at every prefix. The [independent endpoint rule](first_map.rs) keeps
both affinities. Deletion maps every offset to zero. Reinsertion moves
only downstream endpoints to the new end. No change keeps the entire
span. In particular, a pair of endpoints that collapsed on deletion
can separate again. This is position transport through changes. Local
Undo restoring a separately saved selection has a different contract.

[Resolution](first_position.rs) establishes the exact width, valid
offsets and rejection cases for any position in each resulting tree.
At the end of a sequence of any length [both endpoints](first_tracked.rs)
are resolved against that same tree. Each selects the text child with
the requested scalar offset while visible or the empty paragraph at
offset zero while hidden. The inverse block start is zero.

An optional [document and selection checkpoint](first_saved.rs) runs
the production save and restore on the resulting document and mapped
span. The harness requires a UTF-8 length below `u32::MAX` when saving,
since this format reserves the all-ones length. The proof derives the
storage and span bounds from the actual published tree. It obtains
content, structure and directional selection preservation on success,
or the capacity error. The checkpoint does not save the operation log.

#### Saved selections for the first local group

[Local history](first_local.rs) starts with any valid span on the
initial empty paragraph. The usual saved result is the caret derived
from the staged insertion. An optional explicit span exercises history
with any other valid selection on the preview, including reversed
ranges. The first published revision agrees with the preview on the
paragraph, text, local IDs, live shared keys and change records.
For a sequence of Undo and Redo commands, the text is visible
at prefix zero and exactly when the most recent command is Redo at
a later prefix. This prediction uses only the commands. Each prefix
has the corresponding tree, live and permanent IDs, exact insertion,
deletion or empty change, and the original after or before span
respectively. Span equality includes both offsets, direction and both
affinities. The final span and tree can use the same checkpoint as
above.

* [Capture and resolution](first_handles.rs) use the session's
  `Selection::capture` and `Selection::resolve` with the production
  anchor functions. The harness captures the before handle on the
  original tree and resolves it back to the input span before staging.
  It captures the after handle on the preview with its own bindings
  and the admitted text replica. During replay it resolves the saved
  handles on the published tree.
  The empty paragraph keeps its boundary key.
  The visible text uses the insertion ID and scalar indices. A saved
  endpoint describes its original position independently of the
  current live map. The proof derives the capture width and the
  direct lookup witness from each pertinent revision.
* [`first_group::begin`](first_group.rs) uses the admitted ID and
  saved handles to call [`publication::finish`](../crates/stratalith-core/src/engine/publication.rs)
  with one record and a successful result. The single transition from
  empty history opens one group with the supplied optional typing time
  in nanoseconds and advances the clock from zero to one. The first
  ID is recorded in the empty writer table. Each available command
  restores the corresponding handle, [closes the group](document_cycle.rs)
  and advances the clock once. The dependency vector read from the
  table contains just the previous local operation. The newly
  committed log entry supplies the next head. An unavailable command
  preserves the history, selection, clock, heads, log, effects, tree
  and bindings. Repeating a request is allowed.
* At every prefix the original typing timestamp is preserved. The
  group stays open exactly while every request so far has been Redo,
  including the empty prefix. All such requests are unavailable.
  The first Undo closes the group permanently for this trace. For
  the current selection and any proposed next timestamp, the
  [grouping predicate](first_local.rs) holds exactly when the group
  is still open and both times are present with a gap from zero
  through 500,000,000 ns inclusive.
* [Log preservation](first_local_log.rs) uses the applied reversal,
  the insertion's origins and the unchanged structural index to
  establish the exact visible IDs and the inputs to the next
  structural refresh. The harness skips refresh for an unavailable
  request. Every actual refresh changes visibility, so this proof
  only needs the scalar count to fit `usize` and at most `2^32`
  scalars for the character IDs. The number of requests must be
  below `u64::MAX` to leave room for the first timestamp.

The [local witness](first_local.rs) starts with opposite affinities
at offset zero and inserts `猫🌱` at 500,000,000 ns. Neither link nor
shortcut conversion is triggered. The downstream anchor follows the
insertion while the upstream focus stays at zero. The saved command
caret is upstream at offset two. After an unavailable Redo the group
can extend at 1,000,000,000 ns. One nanosecond later or with no time,
it cannot. The witness then requests Undo twice and Redo twice. Only
the first request of each pair issues a record. The restored group
cannot extend even at 1,000,000,000 ns. The final clock reads three
and the checkpoint receives the restored command caret.

These harnesses compose production functions from input planning through
one plain insertion step. The caller supplies a session ID, initial
block positions, a URL classification and an optional time in nanoseconds.
When the shortcut flag is set, the result concerns the plain step
alone. The [editor dispatch](../crates/stratalith-core/src/engine/command.rs)
still has to establish the route for a general owned selection, convert
`Duration` to nanoseconds and discharge the [submission conditions](#history-publication-for-staged-commands)
after any shortcut. Open obligations include URL parsing, shortcut
execution, general splices, [suffix relocation](../crates/stratalith-core/src/collaboration/tree/anchors.rs)
outside this first insertion, the general diff fallback, session allocation,
atomic document and log publication, intervening user selection changes,
grouping an actual second input and restoring trees across multiple groups.

[Command tests](../crates/stratalith-core/src/engine/command.rs) check
nanosecond timing, sibling preservation and both affinities in nested
blocks. A list shortcut checks two distinct steps and fresh IDs.
The [public engine regression](../crates/stratalith-core/src/engine.rs)
types again after an unavailable Redo. It checks grouping at 500 ms,
a separate group one nanosecond later and a separate group at 500 ms
after a successful Undo and Redo.

The [editor regression](../crates/stratalith-core/src/collaboration/tree/first_tests.rs)
checks that the public command on an empty paragraph actually generates
this patch for a 1,027-scalar string. It checks snapshots, node identity
and selection, then targets the original scalar IDs on either side of a
chunk boundary after Redo. Another case delivers concurrent history
updates to two editors in different orders with duplicates and a
missing dependency followed by a retry. Both editors restore the same
draft, a backward selection and the original character targets.
A further regression moves the selection between requests and checks
restoration on both sides of a run boundary splitting a combining
sequence. Other cases check consecutive local IDs and history after
empty input, unavailable requests and a foreign selection, and the
next outgoing dependencies after reordered and repeated deliveries
from writers with different byte prefixes. [Replica tests](../crates/stratalith-replica/tests/first.rs)
compare visible, hidden and unknown IDs under concurrent insertions,
overlapping deletions and repeated history changes.
The [WASM test](wasm.mjs) checks the full draft bytes and selection after
the first insertion and both history commands. The [multi-node tests](../crates/stratalith-core/src/collaboration/tree/undo_tests.rs)
exercise duplicate deliveries, conflicting records and rejection of a
late invalid edit followed by a corrected retry under the same ID.
The [native draft test](../crates/stratalith-core/tests/snapshot.rs)
and [WASM host test](wasm.mjs) replace a backward selection across
two empty paragraphs, an empty heading and a Unicode paragraph. They
check the saved bytes after replacement and two undo and redo cycles.
The native test also checks restoration of the original block IDs.
These checks provide examples for the still-open projection obligations.

Open obligations include deriving the starting relation and mark origins
from all patch paths, maintaining writer heads through general edits
and recovery, converting typing times, projecting structural edits,
restoring local IDs safely and resolving saved handles after arbitrary
tree changes. The proof composes the log and
history functions directly. It does not cover the surrounding
`EditorEngine::execute` closure, interleaved new patches, whole-command
atomicity or allocator exhaustion. In particular, general multi-node
patches preflight the complete list. A proof must still show that each
subsequent existing-text update succeeds, so a later failure cannot
leave an earlier update committed. The existing-text callbacks, identity
and relocation metadata and the public `TextReplica::apply` dispatch
remain outside the first-patch result.

## Remaining trust boundaries

The [draft API](../crates/stratalith-core/src/engine/snapshot.rs) starts
from session-owned selection handles. Their resolution to block positions,
[public error conversion](../crates/stratalith-document/src/binary.rs),
the surrounding editor methods, seeding a fresh replica after validation,
and publication or failure atomicity at the WASM boundary remain open.
The [native draft regressions](../crates/stratalith-core/tests/snapshot.rs)
and [WASM checks](wasm.mjs) exercise these paths on finite inputs.
The WASM fixtures include adjacent empty paragraphs, an empty heading,
and malformed UTF-8 at word boundaries, constructed without Markdown.

The [session anchor methods](../crates/stratalith-core/src/collaboration/tree/anchors.rs)
must still establish that the document, ID map and text replicas describe
the same revision across general edits. Capture uses width agreement for
the selected field. Agreement of the full text, the direct reader's
`located` condition, inline boundary handling and fallback after a target
disappears need proofs from the surrounding editor paths. The separate
[predecessor contract](mark_bounds.rs) remains open for membership,
anchored insertion and deletion in the
[union string](../crates/stratalith-replica/src/text/union.rs). Global session
allocation uses a checked successor and returns `SessionExhausted` at
`usize::MAX`. The successor is verified. Atomic allocation, uniqueness
across concurrent calls, retry progress, character relocation and missing
targets after remote changes or undo remain outside that composition. The
[public API regression](../crates/stratalith-core/tests/selection.rs)
checks immediate round trips on 2,116 ordered endpoint pairs. The
[WASM fixtures](wasm.mjs) exercise 3,264 directional drafts with
different neighboring inlines, plus 288 out-of-range restores that
must leave the open draft intact. These are finite checks.

The shared WASM input proof ends at the Rust slice. On preparation failure
the host receives a null pointer. The [browser](../packages/browser/src/markdown.ts)
checks the length before narrowing to 32 bits and checks the pointer before
writing. Raw pointer conversion, host writes, dispatch, all output allocations
and publication are outside the proof. [Runtime checks](wasm.mjs) submit
lengths `0x80000000` and `0xffffffff` to both input paths. A separate run
caps linear memory at 16 MiB and requests 32 MiB to exercise an actual
reservation failure within the integer limit. Both runs check
stale input rejection, unchanged draft and history, and recovery after a
successful preparation. The limited-memory run also exercises
`loadMarkdown` with the production browser adapter and checks that a failed
restore leaves the previous edit undoable.

The [UTF-8 implementation](../crates/stratalith-codec/src/utf8.rs) calls
`str::from_utf8_unchecked` only after establishing `valid_utf8` for the same
immutable slice. The 16-byte ASCII path checks every high bit with two
word masks, then applies the single-scalar validity rule by induction. All
other sequences use the scalar path. This uses Verus’s UTF-8 definitions and the
standard library contract for the conversion. The [writer](../crates/stratalith-codec/src/field.rs)
checks target buffer length and propagates reservation errors. The current
model does not guarantee allocation success or safe rejection of every
heap exhaustion, including string copies, traversal stacks and arena growth.
The separate operation writer `write_kind` still expects its payload to fit.

A draft reopens with empty undo history. Replica checkpoint and update
replay have distinct requirements. The browser wire reader and selection
extraction both use explicit stacks. The [DOM renderer](../packages/browser/src/rich-text.ts)
still has recursive paths and serializes subtrees as JSON for reuse keys.
Reading a deep draft does not establish that a particular UI can render
it or that every subsequent command is safe at that depth.

The [replica capacity](chain_capacity.rs) and [display](chain_display.rs)
lemmas extend the tail proof below. With valid forests before and after
the specified tail attachment and at most `u32::MAX + 1` added scalars, the
full sequence of IDs grows by exactly the inserted length. For a fixed
sequence of undo records, the visible sequence extends by the inserted
text exactly when the insertion is visible. Connecting these conditional
claims to arbitrary interleaved public operations remains open.

The production arena stores nodes under the u64 carried by NodeId. The
proof uses the standard Verus HashMap contracts for u64 keys. It covers
arbitrary payloads. The structural proof uses the production node type
parameterized by its kind. The supplied-ID and checked fresh insertion paths validate placement
before mutation. Establishing move compatibility at every command site,
all other insertion paths and the iterator-based public placement API remains open.
The [wrap sequence proof](exhaustion_run.rs) establishes the order of
roots and child lists. Comparing two cursors in different blocks after
moves, identifying the first error in a failed batch and verifying the
general fallback handler remain separate obligations. A regression test checks cursor mapping
for a quote between two insertions. The structural
join proof starts with two live nodes and stops before normalization.
The separate [normalization proof](trace.rs) uses the production empty-string
test and string append to establish local changes to a sequence of cursor
widths. Any finite sequence of zero-width removals and adjacent merges
with representable sums preserves total width. The append also preserves
the concatenated Unicode scalar sequence. Subtree length and node offset lookup call the verified stack step
directly. Other APIs, including public cursor iteration,
still use standard iterator adapters whose outputs must be connected to
the traversal proof.
It also remains to show that the normalization loop produces only
these changes, including when it removes empty containers. Paragraph kind
checks and joins across different parents remain outside the join proof. Bulk transfer and relocation proofs cover individual
steps of list commands. Establishing the required parent chains after earlier edits,
including the choice of the preceding sibling, remains open. The removal proof connects pruning to the immediate deletion
record and the post-pruning block width. [Deferred
records](#positions-across-structural-transactions) are connected for
batches of node insertions, removals and whole-field replacements.
For copying, [arena append](../crates/stratalith-document/src/document/node.rs)
preserves the arena and root list on exhaustion. The [forest proof](forest.rs)
for a successful append requires a valid destination and one available ID.
[Fragment extraction](../crates/stratalith-document/src/document/extract.rs)
uses a separate destination arena and maps ID exhaustion there to
`PositionError::NodeIdExhausted`. The extraction loop, destination choice
and equivalence of the copied subtree to its source remain open. The
arena bounds proof relates the size of the live map to the lengths of
a live ancestor path and a duplicate-free traversal of live nodes.
The connection to collaborative history still needs a proof.
The `resolve` theorem connects both production searches.
For a live target with a nearest text block of representable width, the
offset lookup succeeds exactly when every proper ancestor through that
block expands its children. The `replace_on_path` theorem uses the same
arena for lookup, field selection, replacement and remapping a valid cursor.
It requires an indexed forest with matching roots, an exposed editable
target, a block size matching the subtree width and a representable new
size. The preceding records must satisfy the transition relation, ending
at the current block sizes. The cursor must be valid before those records.
The separate `replace_hidden` proof covers an editable target with a nearest
text block that skips it, such as text in an image description. It accepts
any existing change buffer. The `replace_without_block` proof covers missing IDs and targets with no
enclosing text block. The implementation under verification handles lookup,
field selection, the write and record generation. The visible and hidden
proofs also run the read-only searches to establish visibility. The public
error conversion, edit dispatch and generation of valid preceding records
by arbitrary transactions remain outside these theorems.

The `transactions` induction uses the postcondition of `invoke`, a verification
harness that passes the document, selection and edits directly to the production
`Document::apply_edits`. Each call must meet `transactions::supported`
in its input document. This harness still requires enough IDs for every
wrap in the current batch, including edits after a failure. The separate
[wrap sequence proof](#quote-and-list-transactions) permits exhaustion.
The underlying staging and application contracts for mixed batches
require a sound document and support for the edits. They can establish
rollback without assuming that all wraps fit. Two conditions can establish
the replacement preconditions.

* `initial::sufficient` uses only the starting tree and the edit list. Each
  replacement must initially name a live editable field with a nearest text
  block. For every such block, its initial cursor width plus the **sum of the
  Unicode scalar counts of all replacement strings in the batch** must fit
  in `usize`. Repeated writes count separately. This conservative bound
  includes hidden text and writes to other blocks and gives no credit for
  removals. It is a proof condition, not a runtime rejection rule.
* `mixed::supported` also covers batches that exceed this bound when each
  replacement satisfies the target and width conditions in every intermediate
  tree reachable at its step under the staging contract. This condition also
  permits code block insertions. At every reachable prefix before an insertion,
  the target must be a live code block or, for `InsertText`, a paragraph or heading
  with exactly one direct `Text` or inline `Code` child. The downstream end
  of inline code is excluded. The fallback that inserts a plain text sibling
  is covered by a regression test. Mixed operations on such blocks use
  the intermediate tree. Plain text insertion batches have a separate
  input-only proof below.
  An out-of-range offset fails the
  staged step. The transaction then preserves the input document and
  selection. A `Delete` must have both endpoints in the same live code
  block at its step. Both offsets are checked against its current scalar
  length. Out-of-range endpoints reject the entire transaction, including
  earlier staged allocations. No insertion width budget is required. The input-only
  `initial::sufficient` and `from_initial` results cover replacements and wraps.

For a batch satisfying `plain::batch`, the production staging and application
contracts use only the starting document and requested insertions. Each
target paragraph or heading must have one direct `Text` or `Code` child. Code blocks
store their own text and accept both `InsertText` and `InsertHardBreak`.
A hard break inserts a single LF. With a valid selection or no selection,
success is equivalent to `plain::valid`. Each
offset must fit the text produced by earlier insertions into its own block,
including for empty input. An invalid offset rolls back the entire batch.
On success, `plain::expected` specifies the exact text by concatenating the
prefix, input and suffix at each step. This includes untouched plain blocks.
For inline code, the proof preserves the code node and its ID. Downstream
input at the current end would create a sibling and is excluded. Upstream
input there is supported. The boundary uses the scalar count immediately
before each edit. Childless paragraphs and headings, nested marks and
hard breaks outside code blocks remain outside this proof.

For any finite sequence of such batches with a tracked selection,
`transactions::plain_sequence` derives the result of each call from the
original document and edits. All targets must be eligible in the initial
document. `direct_inputs` checks the inline code boundary using the predicted
contents after earlier transactions and earlier edits in the current batch.
The prediction keeps the exact scalar sequence for each block and
discards the whole batch on an invalid offset. At every prefix the production
document has those contents. Paragraphs and headings retain their child IDs,
headings retain their level and code blocks retain their language. The
combined log maps the initial selection to the current one. Rejected calls preserve both the document and selection.

Each prefix also preserves the tree shape and next ID. The proof of
`plain_compose` checks that later transactions cannot gain new direct
insertion targets by changing a node kind. Thus nodes outside the initial
set of direct leaves retain their values throughout the sequence.
For two runs from the same document with the same batches and independently
valid selections, `direct_runs` proves agreement at any prefix on the
entire tree, node values, next ID, combined records and each transaction's
acceptance decision and records. Both selections follow the same log.
The runs may use different handlers satisfying the verified contracts.
This does not compare error payloads or prove equivalence of platform ABIs.

For the same insertion sequences, `plain::log` predicts the exact ordered
records returned by a successful call. Each nonempty input contributes one
`Change::Insert` with its requested block and offset and the number of Unicode
scalars inserted. A code block hard break contributes one unit. Empty input
contributes no record. At every prefix, `transactions::predicted_log` equals
the concatenation of the actual successful logs. It uses the input-only
success prediction to discard rejected batches, including any records from
their successful early edits.

`transactions::cursor_sequence` also predicts the scalar offset directly
from the commands for every initially valid cursor, including the anchor
and focus. For each accepted batch, an insertion into the cursor's block
advances it by the input's scalar count if the insertion precedes it or
ties it with downstream cursor affinity. Other insertions leave it in
place. Rejected batches contribute no movement. This calculation uses
mathematical integers and does not read the change log. At every prefix
it agrees with the production mapping and the actual tracked endpoints.
The proof derives representability of the recorded length from the
successful insertion before relating it to the mathematical count.

For staged batches interleaving `InsertText`, `InsertHardBreak`, same-block `Delete` and
`ReplaceNodeText` on initially live code blocks with quote and list wraps,
`mixed::code_conditions` derives support from the initial tree and edit list.
Each block starts at its own Unicode scalar count. Insertions add the input
length, a hard break adds one, and a replacement resets only its target to
the new string's scalar count. A valid deletion subtracts the absolute
difference between the two scalar offsets, regardless of direction or
affinity. Equal offsets leave the width unchanged. An invalid range leaves
the tentative width unchanged for checking later replacement bounds.
Wraps preserve each code block's text and ID.
At each replacement the predicted prior width and the replacement length must
fit in `usize`. This input-only proof condition applies even to edits after
a predicted failure. The editor stops at the first error.

Given these conditions and a valid selection or no selection, the batch
succeeds exactly when `mixed::code_fits`, `mixed::batch_targets` and the
[ID bound](#quote-and-list-transactions) all hold. The proof includes
rejection when the remaining IDs cannot cover every wrap in the batch.
Each insertion offset must be at most the predicted
width of its block immediately before that edit. Both deletion endpoints
must satisfy the same bound on their shared block. A lone replacement uses the
separate direct path described above.

For every successful prefix of the production `Staged::apply` calls in a
code batch, `mixed::exact_prefix` proves the exact Unicode scalar sequence
of each initial code block and the complete ordered change log.
`code_history` folds the input edits in order using a map of block texts.
For each replacement it compares the current text of the target with its
new text, deletes the old middle and inserts the new middle. It preserves
the longest common prefix and the longest nonoverlapping common suffix.
All blocks contribute to a single log in edit order. Empty insertions, collapsed deletions and wraps
add no records. A later failure can discard this staged state. The postconditions of
`stage_edits` and `apply_edits` carry the exact result through a successful
commit via `mixed::exact_result`.

For any finite sequence of these batches with a tracked selection,
`transactions::code_transactions` gives the exact scalar width of each
initial code block after every prefix. Starting at its original width,
`committed_width` applies only the batches whose actual result was successful.
A failed transaction leaves the previous width intact. The combined cursor
log maps the original selection to the current selection. This theorem
requires the code batch and ID budget conditions at each call. It includes
single replacements. For those calls, `single_target` proves the target
and width conditions, and `single_widths` relates the committed copy to the
original document for every code block. The sequence theorem uses actual
outcomes, so it does not
predict every call's success from the original document alone.

`transactions::predict_sequence` derives each call's success from the initial
document and commands. It covers code block insertions, hard breaks, same-block deletions and
whole-field replacements interleaved with quote and list wraps. The initial
document and tracked selection must be valid. Text operations must target
initial code blocks. A wrap can name any source ID. The source check
succeeds exactly for paragraphs and headings in the initial document.
An existing-list reference can name any ID.
It resolves only to an initial list, a list created by an earlier successful
transaction, or a list created by a preceding edit in the same batch. The
predicted old width and new scalar count at each replacement must fit in
`usize`. This prediction still assumes enough IDs for each attempted batch
after accounting for earlier predicted successes. For each batch,
`offsets_fit` checks insertion offsets and both deletion endpoints against the
predicted widths after preceding edits in that batch. `succeeds` requires
both `offsets_fit` and `known_targets`. If either check fails,
the next batch starts with the same widths, document, selection and next ID.
The combined log maps the original selection to the actual selection at
every prefix.

`transactions::prediction_run` combines these guarantees for every
boundary of one finite `code_run`. The expected observations use only
the initial document and selection and the requested batches. The proof
requires the planning and size conditions above, enough ID space for each
attempted batch, and a trace satisfying the production call contracts.

- `predicted_state` checks validity, root and child order, parents, live
  IDs, next ID, original node values and the kinds of allocated wrappers.
  Replaying the **predicted** records gives the exact map of code block
  IDs to scalar sequences and consumes the entire predicted log.
- The same predicted records map both selection endpoints and every valid
  initial cursor. The theorem includes the same-block order criterion.
- `predicted_outcome` compares each actual success flag and returned
  records to the prediction. A rejected batch leaves the state unchanged.
  The cumulative production log agrees at every boundary.

The prediction is a Verus specification. It is not a second runtime
editor. This theorem does not compare error payloads, cover other editor
commands or establish Markdown parsing and serialization correctness.

`transactions::execute_plan` verifies a caller of the production
`Document::apply_edits` through `invoke`. The caller accepts two input contracts.
Both require a valid initial document and selection. Neither requires a
trace or assumptions about future results. The loop continues after
rejection and keeps completed calls in ghost history.

- For `plan`, the caller checks supported code edits, replacement sizes
  and ID headroom. `next_planned_call` discharges each call's preconditions.
  At exit the trace satisfies `code_run`, so `prediction_run` gives
  `predicted_state` for the returned document and selection.
- For `insertion_plan`, targets and inline code boundaries are checked
  using `direct_inputs`. `insertion_next` uses the completed prefix to prove
  the next call is supported and consumes no IDs. At exit
  `insertion_finish` establishes `insertion_state`, including the tree
  structure, node values, selection and the predicted scalar offset for
  every initially valid cursor. Its block and affinity are preserved.

For both contracts the caller passes the initial span and each resulting
span to `resolve_span`. The [position proof](resolve_pair.rs) supplies
concrete node positions for anchor and focus. `resolved_run` ties those
witnesses to the actual sequence of calls. At every prefix, both endpoints
are the result of applying the concatenated successful change logs to
the initial span. A rejected batch leaves both document and span unchanged.

Empty plans satisfy both contracts. This caller lives in the verification crate.
It exercises the production transaction path and does not cover the
command dispatch or history management of `EditorEngine`.

The executable verification harness `runner_pair` calls `execute_plan`
twice with the same initial document and identical batches. Either input
contract suffices. The handlers and valid tracked selections may differ.
The next IDs, roots, node IDs, parent links, child order and node values
agree. Both selections follow the same predicted log. Equal starting
selections yield equal final selections, and exchanging anchor and focus
exchanges their final positions. This keeps positions embedded in the
edits fixed. Commands generated from different selections may themselves
differ and are outside this comparison. For code plans, `runner_code` establishes uniqueness at any
predicted boundary by comparing original code contents from replay and
identifying the allocating edit for each fresh node. For insertion plans,
the comparison uses the preserved tree and predicted leaf contents.
This result concerns logical document values and selections. It does
not compare allocation layouts, error details or platform bindings.

At every transaction boundary, `mixed::preserves_kinds` guarantees that
every node in the initial document is still present under its original ID.
Code blocks retain their language, including the absence of a language.
All other original nodes retain their entire `NodeKind` value, including
inline text. This property permits wraps to allocate new containers and
change links.

When `predicted_ids` is zero, `predict_sequence` also guarantees
`mixed::same_shape` between the initial document and the current document.
The root sequence, set of live IDs, node IDs, parent links and ordered child
sequences all agree. This includes prefixes with failed batches that staged
wraps, provided no wrap committed. The next unused ID is unchanged as well.

Under the same hypotheses, `transactions::exact_sequence` predicts each
initial code block's full text and the ordered change log across all blocks
for every transaction prefix, including lone replacements and batches
with replacements on multiple code blocks. The theorem requires
at least one initial code block. `predicted_history` reads only the original
document and input batches. It tests offsets against predicted widths before
appending a batch's records. A rejected batch contributes no changes, even
when some of its staged edits succeeded.

`replacement::replay_code_write` starts from a sound document, a code
block, scalar lengths representable as `usize`, and the production
`write_result` contract for a successful replacement with its own records.
There are at most two records. Each deletion removes a nonempty range
within the current scalar sequence. Each insertion uses a valid offset
in the intermediate sequence and a nonempty slice at that offset in the
replacement argument. The records contain lengths, so the inserted
characters must come from that argument. Replay reconstructs the actual
post-write text. Adding inserted lengths and subtracting deleted lengths
gives its scalar count, with all intermediate counts in range. This
theorem concerns an individual code write. It does not reconstruct an
arbitrary transaction from a change log alone.

The Rust test `code_replacement_records_reconstruct_text_from_inserted_slices`
replays 64 input pairs, including empty strings, overlapping repeated
characters, emoji, a combining mark and a line break.

`replacement::replay_staged` uses the postcondition of a successful
production `Staged::apply` call on a sound document. It isolates the
new records after any earlier staged records. It covers code block
replacement, same-code-block deletion, hard breaks in code and direct
text insertion in code or a block with a single text or inline code leaf.
Insertion requires the resulting scalar length to fit in `usize`.
Replacement retains the size conditions above. Each record fits the
intermediate text. Replaying the new records with inserted slices from
the resulting text recovers that text and yields its exact scalar count.
For typing, `replay_typed` also proves that the slice at the insertion
offset equals the input, including a newline for a hard break. The Rust
test `replay_direct_edits_from_each_record_and_its_input` uses the edit
input to check replay, including empty edits and a reversed deletion.
This is a single staged step and does not assert that the enclosing
transaction commits.

`replacement::replay_prefix` composes these steps for any finite
successful staged prefix of direct edits on one block, from a sound
starting state. Each step must satisfy `direct_edit` at the point of
application. Reconstruction uses the starting scalar sequence, the edits
and the records grouped by edit. It reads no intermediate or final text.
Typing supplies the whole insertion, hard breaks supply a newline, and a
replacement supplies only the slice addressed by its insertion record.
Deletion needs no input characters. Concatenating all groups gives exactly
the records appended to the starting log, at most two per edit.
This grouped formulation uses log lengths at staged boundaries.

Under the same conditions, `replacement::replay_flat` removes the need to
supply group boundaries. Its specification `read_flat` takes the original
text, edits and a flat stream of appended records. It infers each record
count from the next edit and the reconstructed text so far. For a
replacement this uses the maximal matching prefix and nonoverlapping
suffix. At every edit boundary, the text agrees with the staged document
and the consumed stream prefix matches exactly the appended records.
Any extra trailing records remain unread. This is a proof about successful
staged steps, without a requirement that the enclosing transaction commit.
It does not validate arbitrary or corrupted record streams.

`replacement::replay_boundaries` handles interleaved edits on any number
of initial code blocks and quote/list wrapping. It requires a clean
staging origin, a `mixed::code_batch` and a successful staged prefix.
Given the original code texts, the edit sequence and the single flat
log at the end of that prefix, `read_blocks` reconstructs every initial
code block's text at every earlier edit boundary, including the final
boundary. Its consumed records equal the staged log at that boundary.
Wrapping consumes no records. The specification reconstructs code text
only. It does not reconstruct tree links or handle failed steps.

`mixed::exact_result` includes `replacement::committed`. Replay consumes
the entire returned log and agrees with the resulting text of every
initial code block. `commit_staged` proves this for completed batches and
`commit_single` handles the separate single-replacement path with a
tracked selection. For any transaction in a planned `code_run`,
`transactions::replay_transaction` obtains this guarantee on success.
On rejection the document and selection are unchanged and there are no
committed records. Replay here uses each transaction's starting document
and its own returned log.

`transactions::replay_sequence` carries the reconstructed code texts
across any finite prefix of a planned run. The specification starts with
the initial code texts and uses the requested batches and each outcome
(success with a flat log, or rejection). It reads no later document.
At each transaction boundary the reconstructed map has exactly the
actual code block IDs and Unicode scalar sequences. The number of records
consumed equals the length of the cumulative committed log. Failed
batches leave both values unchanged. Transaction boundaries and success
flags are inputs. This theorem does not replay the tree or selection.

`transactions::replay_stream_state` removes the need for per-transaction
outcomes and log boundaries. The requested edits must still be grouped
into transactions. Given the initial document and a single flat log from
a planned run, `replay_stream` uses `succeeds` to skip rejected batches.
It computes the exact code text map and record position at each transaction
boundary. The consumed prefix equals the cumulative committed log and
maps the initial selection to the actual selection at that boundary.
`replacement::read_with_tail` proves that later records do not affect
earlier reads. The last boundary consumes the entire log. This assumes
the genuine production log and does not validate untrusted input.

The Rust test `replay_across_commits_skips_a_failed_batch_between_writes`
checks two code blocks across five transactions, including a failed
staged batch, wrapping, single replacements and an unchanged replacement.
It replays a single stream and checks acceptance, record counts, code
texts and both selection endpoints against separately saved checkpoints.

The Rust test `replay_code_batch_prefixes_without_reading_intermediate_text`
checks two code blocks after each step of a batch with typing, replacements,
an empty deletion, a hard break, forward and reversed deletion, and quote
and list wrapping. It infers the boundaries from the inputs and replays
the flat log returned by applying the full batch after a rejected attempt.
It also compares the committed document and selection with the staged
result and its selection mapping.

`transactions::record_origin` associates each position in the cumulative
production log with a unique successful transaction and an edit within it.
The transaction and edit prefix lengths stay at or below the position
until the corresponding operation and exceed it thereafter. The record
equals the entry at the resulting local offset in the predicted edit log,
using the code text immediately before that edit. This distinguishes even
identical records. Rejected transactions and edits with empty logs cover
no positions. The Rust test
`identical_records_keep_their_positions_across_noops_and_rollback`
checks three identical deletion/insertion pairs across four transactions.

`transactions::run_history` proves the predicted log equals the cumulative
production log under the same planning and capacity conditions, including
documents with no initial code block. In that case every valid initial
cursor remains valid at its original block, offset and affinity, and the
tracked selection stays unchanged at every transaction boundary.

`transactions::code_cursors` uses this log to compute both selection
endpoints and the mapped offset of every valid initial cursor. `scalar_offset` uses mathematical integers. A deletion
subtracts the number of removed scalars strictly before the cursor. An
insertion moves a cursor at the insertion point only for downstream
affinity. Replacements apply these rules in deletion then insertion order.
The proof shows that only insertion and deletion records occur, that the
integer offsets agree with production offsets at every record boundary,
and that block and affinity are preserved. Document bounds hold at every
transaction boundary.

`transactions::compare_runs` compares two executions with the same initial
document and input batches. It uses the hypotheses of `exact_sequence`
except that the initial document need not contain a code block.
Without one, the predicted set of code targets stays empty. The planning
conditions then allow only wrapping operations. `no_code_batches` proves
that every prefix has an empty cursor change log, even when successful
wraps change the tree or rejected batches roll back.
The tracked selections may differ, and each handler must satisfy the
contract of `invoke`. At every transaction boundary the executions agree
on tree shape, node values (including code language and scalar contents),
the next unused ID and the cumulative log. Each batch has the same success
flag and change records in both runs. The shared log maps each initial
selection to its own final selection, so equal initial selections yield
equal final selections. This comparison excludes error payloads and storage
layout. It does not establish equivalence of native and WASM binaries or
cover arbitrary editor commands.

The Rust test `different_tracked_selections_observe_the_same_code_transactions`
checks a concrete example with Unicode replacement, rollback and wrapping.
It also applies each run's records to the other run's initial selection.
`wraps_without_code_preserve_independent_selections_and_emit_no_records`
checks successful wrapping and rollback on a two-paragraph document.
After wrapping it maps and validates every offset with both affinities.

`transactions::untouched_cursor` proves that every valid initial cursor
outside a code block stays at exactly the same block, offset and affinity
after each individual change record, including between the deletion and
insertion of a replacement. This also holds inside a code block when no
successful batch in the prefix inserts, deletes or replaces text there.
Rejected batches may target that block. Wrapping a paragraph may change
its parent without moving a cursor within it. The proof establishes
document bounds at transaction boundaries.

`transactions::untouched_value` compares any two transaction boundaries
in the same run. For every node present at the earlier boundary, the ID remains
live and the kind and payload agree provided no successful batch between
them targets its code text. For code blocks this includes the language
and full Unicode scalar sequence, even if an earlier batch changed the
text. Non-code nodes need no additional restriction. Parent links and
child lists may change during wrapping. For quotes, lists and list items
created during the run, `compare_wrapper` finds the successful operation
that allocated the ID and checks its result at both boundaries.
The Rust test `later_batches_target_only_the_committed_list_after_id_reuse`
checks all three kinds after failed batches and a successful list append.

The Rust test
`committed_changes_skip_other_blocks_even_after_a_staged_edit_there`
checks both affinities and all offsets of a paragraph and a code block
after rollback and a replacement in another block. It compares node
values against a snapshot taken after an earlier code replacement and
checks that wrapping changed the paragraph's parent.

For two valid initial cursors in the same block with offsets `p <= q`,
`cursor_order` characterizes strict reversal at every record boundary.
The mapped offset of `p` exceeds that of `q` exactly when all three
conditions hold.

- `p` has downstream affinity and `q` has upstream affinity.
- A nonempty insertion occurred at their shared offset while they coincided.
- No later deletion in that block covered both current offsets, counting
  both boundaries of the deleted range.

The last two conditions refer to the most recent such insertion.
A replacement can collapse the cursors and separate them in the same
transaction. Cursors with equal affinity retain their weak order.
This describes the current mapping behavior and makes no claim about
which selection direction a user would prefer.

`predicted_ids` counts two IDs per new list and one per other wrap in
successful batches only. Each batch must have room for all its wraps during
staging, even if an insertion or deletion will fail. The next batch can use all IDs
released by rollback. The proof establishes the exact next ID at every
prefix without using the runtime results to compute the prediction.
At the same boundaries, `mixed::allocated` gives the exact set of live
node IDs. An ID is live if and only if it was initially live or lies in
the half-open interval from the initial next ID to the predicted next ID.
Gaps below the initial next ID remain gaps. A failed transaction leaves
no staged nodes in the committed document.

`transactions::interval_ids` extends this characterization to any two
transaction boundaries in a planned run. All earlier live IDs persist.
The newly live IDs are exactly the half-open range between the two next
IDs. For each such ID, `issued_by` identifies a successful transaction in
the interval. The ID is absent at every boundary up to and including the
start of that transaction and present at every subsequent boundary in
the run. This uniqueness concerns committed states only.

`transactions::issued_edit` identifies the unique edit within that
transaction whose ID range contains the new ID. It also proves that
the nodes allocated by that edit have the predicted kinds at the later
boundary. A text edit has an empty ID range. The Rust test
`same_batch_list_target_must_already_be_a_list` checks a quote, a new
list and its first item, then a hard break and another list item in a
single successful batch following three rejected attempts.

For a successful code batch, `transactions::wrapper_ids` also predicts the
kind at each new ID at every later transaction boundary. The first ID for
an edit is the initial next ID plus the cost of prior committed batches
and the cost of preceding edits in the same batch. A quote creates a
`BlockQuote` there. Appending to a known list creates one
`ListItem`. A new list creates a tight `List` of the requested kind followed
by a `ListItem` at the next ID. Later edits may change their children.
The prediction does not require the current links to match the original
links at creation.

For the same code transaction sequences, `predicted_parents` computes the
parent of every live node after every prefix, including new wrappers.
A quote inherits the block's old parent and becomes the block's parent.
A new list inherits the old parent and contains a new item. Appending
to an existing list places a new item under that list. In both cases
the item becomes the block's parent. Other existing parent links stay
unchanged. A rejected batch leaves the whole parent map intact. This
determines root membership and direct parent links.

Under the same hypotheses, `transactions::predicted_order` computes the
ordered root sequence and each node's ordered child sequence after every
transaction prefix. [The order specification](order.rs) represents the
root sequence under `None` and each child sequence under its parent's ID.
It inserts a quote or new list immediately before the target block, appends
a list item when needed, then moves the block into the empty wrapper or
item. Appending to an existing list leaves its previous items in order.
The source container remains even when the move empties it. Text edits
preserve all sequences. Rejected batches retain the prior order.

`predict_sequence` proves equality of this entire map with the committed
document, including after repeated wraps. Together with the live ID and
parent predictions this determines the ordered tree structure for the
supported code batches.

`known_list` derives available list IDs from the initial document and the
predicted outcomes of earlier batches. Only a successful new-list edit
adds an ID, using the allocation offset of the list itself. A rejected
creation contributes nothing, even if a later quote uses that same ID.
`advance_targets` proves that the predicted list IDs are exactly the IDs
of live lists and that the set of wrappable blocks never changes.
`target_source` traces each newly live list to the edit that allocated
it and rules out new paragraphs and headings. `resolve_targets` proves
that the predicted source and destination checks agree with actual batch
eligibility. A missing source, code block, inline leaf or wrapper rejects
the entire batch, even if earlier edits succeeded. The regression test
`invalid_wrap_sources_roll_back_before_a_later_valid_wrap` covers these
cases and a successful retry.

Within a batch, `mixed::earlier_list` requires a strictly earlier new-list
edit whose predicted first ID matches the requested list. If execution
reaches that reference, `mixed::staged_target` proves the list exists in
the staged document and is still a list. A later invalid offset discards
both the list and all appended items.

Conversely, `mixed::successful_targets` proves that every successful code
batch satisfies `batch_targets`. Each paragraph or heading wrapped by the
batch existed at entry. Each referenced list either existed at entry or
was created by a strictly earlier new-list edit at the referenced ID.

For one code batch with a valid initial document and tracked selection,
sufficient ID space and the usual code-target and width conditions,
`transactions::invalid_list_reference` proves rejection, unchanged document
and selection, and an empty contribution to the committed log if an
existing-list reference names either an ID not yet issued at that step or
a list item allocated earlier in the batch. It does not identify the first
error if other edits are invalid. The regression test
`same_batch_list_target_must_already_be_a_list` exercises both cases.
The multi-transaction prediction also handles invalid list references.
An invalid reference rejects the entire batch, so the next prediction
uses the prior widths, ordered tree, list IDs, allocator and cursor log.
The regression test `later_batches_target_only_the_committed_list_after_id_reuse`
checks a successful append after multiple rejections.

`initial::discharge` proves `mixed::supported` from `initial::sufficient`
and document soundness for replacements and wraps. It needs no ID budget.
`mixed::code_conditions` likewise derives support from `mixed::code_batch`
at any counter value. To guarantee success for a supported mixed batch,
it suffices to have a valid selection or no selection, enough IDs for
all wraps, eligible wrap targets at entry and valid insertion and deletion
offsets at every reachable step (`mixed::offsets_ok`).

The `transactions` induction derives the validity of each subsequent selection and document
from the initial state. It allows another call after a rejection. The combined
log is a mathematical sequence, so the proof does not require allocating a
single buffer for the entire history. A regression test compares a mixed
transaction with separate commands and checks rollback after a late invalid
list target.

The `from_initial` induction removes the need to check `supported` separately
at every transaction boundary. Its input condition `prepared` uses the same
conservative calculation across the entire sequence. Each replacement target
must be editable with a nearest text block in the original document. Each such
block’s initial width plus all replacement strings’ scalar counts across all
batches must fit in `usize`. The initial next ID plus the total number of IDs
for every planned wrap must fit in `u64`. These sums include attempted edits
in batches that may fail. No assumption that the batches succeed is necessary.
The theorem applies to any prefix, including an empty sequence.
The per-call theorem can handle sequences that exceed these cumulative
bounds when each call still meets `transactions::supported`.

For the same prepared sequence, `from_initial` also proves that each batch
whose wrap targets are eligible in the initial document succeeds, even after
an earlier rejection. Each wrap must refer to a paragraph or heading, and
each existing-list target must refer to a list. These kinds and IDs survive
every supported batch. When all batches meet this condition, `all_succeed`
proves that every call succeeds and the final next ID advances by exactly
the total planned wrap cost. This sufficient condition does not require
predicting the IDs of lists created later. Calls referring to such lists
can still be covered by the general preservation theorem. A regression test
reuses a paragraph and an existing list after a move and a rejected batch.

The `tracked_batch` theorem composes the production staging loop with
`commit_tracked`. It requires an initial staging invariant, preservation
by each successful edit, and a finalizer that returns a valid change trace
connecting the original and staged block sizes. Under those hypotheses,
staging or mapping failure preserves the original document and selection.
Success leaves both endpoints within the new block sizes.
[Structural changes](#positions-across-structural-transactions) establish
the endpoint result directly by following the actual log, including a cut
that leaves no valid destination. For other mixed command sequences, the concrete
`Staged::apply` and `Staged::finish` callbacks must also establish those
invariants and the effects of preparation and finalization on the log.
Removing the width premises for selected replacements remains open.

### Editor text replacement

[`text_step::prepare`](../crates/stratalith-core/src/engine/command/text_step.rs)
uses the [edit builder](../crates/stratalith-core/src/engine/command/empty_text.rs)
to produce a single `InsertNode`
for nonempty input at identical positions at offset zero in a childless
paragraph or heading with a fresh ID available. Under the [first-child
bounds](#first-text-child-in-a-nested-block) the result includes the
complete step. The [initial paragraph proof](#first-insertion-undo-and-redo)
follows this case through publication. All other cases return
`Prepared::Inline` using the [replacement builder](../crates/stratalith-core/src/engine/command/replacement.rs).
It emits a deletion exactly when the supplied positions differ, followed by
insertion at the start exactly when the input is nonempty. Position
equality includes affinity. The cursor to map is downstream at the
start. The resulting affinity is upstream for nonempty input and the
start affinity otherwise. Both routes retain the supplied optional
time only for typing.
The shared `BlockSpan::new` constructor preserves both endpoints.

For ordered, in-bounds endpoints in one live code block of a sound
document, `transactions::replacement_stage` passes that vector through
the [shared collector](#collecting-edits) to `Transaction::stage`. Staging
succeeds, preserves the tree shape and next ID, and replaces exactly the
half-open scalar range with the input. This includes empty ranges and
empty inputs. The [frame proof](replacement_frame.rs) instantiates the
transaction's text history for every other code block. It combines that
result with kind preservation for all other nodes. The original language
of the edited block, every other value and all parent and child lists
survive.

The same-block branch of `selected_endpoints` uses the shared
`local_endpoints` helper. Different offsets are validated and ordered.
Equal offsets return the focus twice, retaining its affinity and skipping
validation as in the original caret path. Thus success of that branch
alone does not establish bounds. Given two valid positions in a single
code block, `replacement_selection` proves the exact splice between the
smaller and larger scalar offsets for either direction and all affinities.

`replacement_stage` proves that the change set deletes the nonempty range
and then inserts the nonempty input, omitting either empty operation.
`replacement_caret` uses the production cursor policy and the public
`get_position_after_edits` method with the saved position wrapped directly.
Mapping downstream places the caret at the smaller offset plus the number
of inserted Unicode scalars. This position is valid in the staged document.
The resulting affinity is upstream after insertion and otherwise comes
from the ordered start. For coincident endpoints that start is the focus.
This describes the replacement step before any shortcut. The engine skips
the step entirely for empty input at a caret. The production
[caret helper](../crates/stratalith-core/src/engine/caret.rs) used by
`EditStep::stage_transaction` sets the resulting affinity and calls
`BlockSpan::caret`. Both endpoints equal the resulting valid position.
[`from_changes`](../crates/stratalith-core/src/engine/caret.rs) connects
the [position conversions](../crates/stratalith-document/src/transaction/mapping.rs)
and public mapping call to that helper. Construction of the full
inline `EditStep` in [`stage_inline`](../crates/stratalith-core/src/engine/command.rs)
remains outside the proof.

#### From a resolved selection to an input plan

The production [planner](../crates/stratalith-core/src/engine/command/input.rs)
takes the resolved dispatch span, target span, input intent and text.
For a sound document and valid target, its
[endpoint selector](../crates/stratalith-core/src/engine/command/endpoints.rs)
orders different blocks by document preorder. Within a block it uses
the policy above. Empty `InsertText` and a collapsed empty `ReplaceRange`
yield no edit. An empty replacement of a nonempty range deletes it.
The command wrapper must still resolve the anchors and supply the
appropriate intent and URL classification.

The planner uses the actual tree accessors to identify a code block or
a paragraph or heading with a sole Text child. The direct path needs
at least one old scalar outside the range. In inline blocks it also
requires a non-URL input with none of the five
[shortcut characters](../crates/stratalith-core/src/engine/command/shortcuts/trigger.rs).
The character scan is verified. The URL parser, link conversion and
effects of shortcuts are open. Code is literal for either URL flag.
Direct cursor addition rejects overflow. The other nonempty requests
are staged with the ordered endpoints and original input. A collapsed
span in one block disables the link attempt without changing the choice
between direct and staged replacement.

For a single code block, [`preview`](input_route.rs) compares the plan with
`replacement_selection` for either intent, any valid target and dispatch
selection, and any valid existing selection. Insertion targets the dispatch
selection. A no-op keeps the existing state, which can differ from the
dispatch selection. Otherwise the staged caret proves the offset fits.
The direct path requests the same caret and splice, and the staged path
carries those same ordered positions with no link or shortcut conversion.

The `typing_run` verification loop calls this comparison at every step
of a finite sequence of strings and arbitrary URL flags. It starts with
two valid endpoints in one code block, then uses the preceding selection.
At every prefix with only empty inputs the entire state is unchanged,
including a nonempty or backward selection. Otherwise the block contains
the original prefix, the concatenated inputs in order and the original
suffix. The caret follows those inputs with upstream affinity. Each
prefix preserves the tree shape, next ID, language and other nodes.
This is a trace of the chooser and staged results. Publishing the edits
through the replica and history remains a separate obligation.

The [mixed input trace](input_sequence.rs) allows explicit replacement
ranges between any two insertions on the same initial code block. Each
insertion uses the previous selection. A separate scalar sequence and
directional span predict each new text and caret from the initial contents
and requests. Only the predicted offsets and block IDs constrain later
targets. The proof derives the actual cursor bounds before each call to
`preview`. Its ghost trace retains the initial state and every returned
state and plan. Each prefix agrees with the prediction and preserves the
frame, including across deletion of the entire body, a subsequent insert
in the empty block, reversed ranges and no-ops. The dispatch span here
is the preceding selection. Like `typing_run`, this comparison ends
before replica publication.

For ordered valid code-block endpoints, `replacement_caret` calls the
production `splice_cursor` used for direct partial splices with the input
scalar count. The staged result establishes that the offset addition fits
in `usize`. The direct calculation agrees with the mapped caret on block,
offset and affinity, including deletion-only replacements. This comparison
does not verify the replica commit.

The production `partial` guard accepts an ordered, in-bounds range
exactly when its length is less than the original scalar count. Empty
bodies and whole-body replacements fail this guard. Given the matching
code block body, `splice_preview` compares the production `direct_splice`
request with staging for the same input. The comparison harness clones
one input for staging and passes the original to the direct request.
The production dispatch still executes only the selected path. The actual replica
[`TextSplice`](../crates/stratalith-replica/src/text/splice.rs) carries
the ordered half-open range and unmodified input. Applying that splice
to the original scalar sequence yields the staged contents, including
at least one original scalar outside the range. The requested caret
matches both staged selection endpoints.

#### Direct patch preparation and history

[`input_patch::route`](input_patch.rs) calls the production planner for
either selection direction. For direct requests it passes the chosen
local node to [`splice_patch::prepare`](../crates/stratalith-core/src/collaboration/tree/splice_patch.rs).
This node is the code block itself or the sole Text child of a paragraph
or heading. Preparation requires a valid `NodeMap`, a well-formed text
map and a ready replica at the chosen key if present. It uses `required`
to resolve the shared key. A missing binding, missing text replica,
reversed range or end past the visible length gives
`UnrepresentableDocument`. Success constructs exactly one text edit,
whose key maps back to the chosen node, with the supplied operation ID
and ordered dependencies.

The harness distinguishes a staged edit or no-op, a direct caret overflow,
and a direct plan with an optional patch. Only the harness converts
preparation failure to an absent patch. It specifies the splice from the
original target offsets and input, together with the caret, affinity and
typing eligibility. The target's direction need not match document order.

[`input_route::prepare`](input_route.rs) combines this result with staging
for a partial code-block edit, including deletion but excluding no-ops.
When the key and replica exist, the replica's rendered scalars must
match the initial block. The proof derives the range bounds and
shows that preparation succeeds exactly when both lookups succeed.
Expanding the deletion spans yields exactly the selected visible IDs.
The preceding ID anchors the unmodified input, or the anchor is absent
at zero. The resulting scalar splice equals the staged text and the
requested caret equals both staged endpoints.

[`binding_input::prepare`](binding_input.rs) starts one step earlier
with consistent registration requests covering the initial document.
It builds both maps and projects the tree. For the block's requested
pair, `required` and `ProjectedDocument::assigned` recover the shared
key and local block. Given a ready replica for that key rendering the
initial body, the patch must exist and target exactly that key.

These comparisons end before admission. The editor must still derive
the registration requests, replica readiness and rendering agreement
from its state, construct dependencies, apply the replacement and
publish the selection. Agreement with staging for arbitrary inline
blocks remains open.

The [one-write history comparison](input_history.rs) uses the same plan
and the production timing filter, ID issuer and history recorder. The
timestamp is eligible exactly for nonempty typing at a collapsed target
equal to the dispatch span. For a successful write the record obeys the
grouping rule, including the 500 ms limit. No-op, planner error, clock
exhaustion and a rejected write leave the supplied history, selection
and clock unchanged. Assumptions include session ownership, history
order and capacity for recording, the time in nanoseconds, and an
external indication of patch acceptance with the resulting anchors.
This comparison covers a single text write. The [conversion cycle](#undo-and-redo-of-a-conversion)
covers local history for two supplied steps. Link conversion and the
full `EditorEngine::execute` commit path remain open.

The replica uses [visible run lookup](../crates/stratalith-replica/src/text/visible.rs)
in both `TextReplica::element_at` and `head_spans`. Given nondecreasing
cumulative visible scalar counts, `locate` succeeds exactly below the
total length and returns the first run ending strictly after the offset,
together with its visible start. Repeated ends from hidden runs are
skipped. For intersecting nonempty half-open ranges, `overlap` computes
the exact inclusive local endpoints within the run.

`UnionString::index` uses `visible::append` for each visited run.
The [index verification loop](visible_index.rs) calls the same helper
on any finite sequence of keys, scalar lengths and visibility decisions
whose visible total fits in `usize`. It proves that each entry retains
its key and stores the sum of visible lengths through that entry. This
establishes the ordering required by `locate`. For every offset below
the total, lookup selects a visible run and an in-range local position
whose global offset is the requested one. Out-of-range lookup returns
`None`. This argument takes the traversal, lengths, visibility decisions
and size bound as inputs. The full rebuild proof below derives the first
three from the run forest and undo state.

The tail-insertion path in `UnionString::replace` uses the same
`visible::append` helper. Given a correct prefix of any length,
`tail_update` proves that appending the remaining entries keeps that
prefix intact and produces exactly the full rebuild's keys and cumulative
ends, including repeated ends for hidden runs. It requires the same run
sequence, lengths and visibility decisions and a representable total.
For current-revision requests, `head_tail_guard` passes the anchor returned
by `head_replace` directly to the production `extends_tail` decision.
Given that anchor and a valid range, the guard accepts exactly an empty
range at the visible end when the tree is empty or the last run is visible.
For empty input, `TextState::replace` clears the anchor before calling
`UnionString::replace`, so even an empty range at the end of a nonempty
tree takes the rebuild path. The guard proof assumes nonempty runs with bounded IDs,
a representable visible total and no earlier run containing the last
scalar ID. A hidden final run therefore forces a rebuild for such requests,
even if the entire visible text is empty. Other revisions can explicitly
anchor to a hidden ID. The proof for the actual tree and registration
loop appears below.

Rust tests compare the actual incremental index with a full traversal
after each of three multi-chunk insertions, including a hidden middle
insertion and an append after its final hidden ID. Another test checks
both the index and rendered text after visible and hidden inputs of
0, 1, 1,023, 1,024, 1,025, 2,048 and 2,049 Unicode scalars.

For historical revisions, `TextRevision::text` calls `visible::render`,
which appends exactly the visible strings in iterator order. Its contract requires a finite iterator
satisfying Verus's iterator laws and an exact item count. For aligned
inputs, `materialize` proves that the index total equals the number of
Unicode scalars in the resulting string. The harness renders first.
On successful return the scalar count is bounded by the UTF-8 byte
length of the string, discharging the index builder's size condition.
This does not prove allocation success or a size bound for an independent
index build before rendering. Each visible run's scalar at
local offset k appears at the sum of preceding visible lengths plus k.
The harness instantiates the iterator with a vector. Alignment requires
matching visibility decisions and scalar lengths in the same order.
The historical rendering proof below verifies the concrete iterator
separately, including that every mapped item is consumed. Historical
visibility decisions can differ from those in the head index.

The replica [element ID helpers](../crates/stratalith-replica/src/text/element.rs)
check the last zero-based scalar index and add a local offset to the
first ID of a run. The validation guard accepts exactly the lengths up
to 2^32 representable by the platform. For accepted lengths, `chunk`
checks ID arithmetic for any nonempty subrange. Its exclusive end becomes
a successor ID only if more text follows.

The production `element::chunk` used by `UnionString::insert` consumes
up to 1,024 Unicode scalars from a nonempty remainder in one scan. It
returns the exact UTF-8 prefix, remaining suffix, first ID and scalar
length. Its child list contains the next ID exactly when text remains.
The `insertion_chunks` harness starts with the production length check
and iterates this helper. It proves that every chunk starts at the ID
promised by the previous chunk, each local scalar retains its original
value and absolute index, and concatenation yields the input. A Rust
test checks real insertion and reindexing around the first two chunk
boundaries, including an exact multiple with no trailing empty run.

The harness also accumulates runs in insertion order. If existing ID
intervals are disjoint and their insertion IDs appear in the prior log,
a fresh insertion preserves disjointness. A nonempty successful insertion
therefore satisfies the final-ID uniqueness premise for this sequence.
`chunk_sequence` iterates this argument from empty for any finite slice
of distinct operation IDs and representable strings. Every emitted run
belongs to a supplied operation, including runs hidden by undo. This
argument concerns ID allocation before map registration and does not
establish traversal order.

The production [run::register](../crates/stratalith-replica/src/text/run.rs)
loop stores the chunks in the replica's BTreeMap. The
[registration proof](registration.rs) requires a well-formed map with
disjoint, valid runs, an unused insertion ID, a starting index of zero
and a scalar count of at most 2^32. Each step preserves every previous
entry and the map layout. A nonfinal chunk may point to an unregistered
successor while the loop runs. On return all those successors are keys.
Each scalar in the input has exactly one owner with the correct character
and there are no other scalar IDs for this insertion. The first key exists
for nonempty input. Each new run has the requested timestamp and no
deletion marks. Empty input leaves the map unchanged. A Rust test inserts
2,050 scalars among visible, deleted and undone siblings and checks their
stored values and visible IDs after reindexing and an interior split.

The [record index](../crates/stratalith-history/src/record_index.rs)
used by `OperationLog::get`, `try_record` and `try_record_with` verifies the production
BTreeMap lookup and commit. Given a valid index, lookup returns the
record at the stored position exactly for keys in the map. Committing
a fresh ID appends the supplied record and maps that ID to its position,
preserving prior mappings and index bounds. These contracts require
Verus's ordering and concrete equality laws for the key type.

The production `apply_new` helper requires a callable edit only when
lookup returns no record. For existing IDs it returns duplicate or
conflict without invoking the callback. When record equality obeys
its Verus specification the two outcomes correspond respectively to
equal and unequal records. For a fresh ID it returns the callback's
result with its postcondition, including the original error on failure.

The [operation log](../crates/stratalith-history/src/operation_log.rs)
uses the same admission check and commit step with and without explicit
caller-owned state. The proof covers initialization, lookup, record
slices and both registration methods. Success appends a clone of the
input at the next position. Duplicate or conflicting IDs leave the log
and explicit state unchanged. Callback failure preserves the log and
allows retry. The caller is responsible for any changes made by a failing
callback. A regression exercises all four outcomes with a mutable vector.

Verus checks the derived Rust `PartialEq` implementations for
`TextOperation`, `TextEdit`, spans and both ID types against their field
specifications. For an existing record, `duplicate` calls `apply_new`
with a callback whose precondition cannot be met. The call is legal
because the lookup supplied a record. The harness proves that the result
is duplicate exactly when IDs, timestamps and edit variants match and
all edit fields agree. Replacement equality includes the optional anchor,
ordered inclusive spans and scalar text. Undo equality includes the
ordered target IDs and flag. A Rust test checks that reordering targets
or changing their count, timestamp or flag conflicts without advancing
the revision.

`accepted_insertions` uses these helpers from an empty index for any
finite sequence of attempts, allowing repeated IDs and failed attempts.
It models callback success as an input and checks the scalar limit.
Each accepted ID maps back to its unique record position. Consequently
`replay_insertions` can invoke `chunk_sequence` without a distinct-ID
premise on the attempts. The [operation order proof](operation_order.rs)
establishes the BTreeMap comparison laws for `OperationId`. The production
comparator checks writer equality first. Equal writers allow it to
skip all 16 byte comparisons and compare sequence and operation numbers
directly. For different writers the first differing byte determines
the order. Both paths implement the same lexicographic specification.
Induction over the remaining writer bytes
establishes transitivity, reversal and agreement with equality. A Rust
test compares this order to the original tuple of fields across all 16
byte positions. This harness borrows the input records. For owned
records the [text log proof](undo_log.rs) connects the generic clone
contract to the derived operation equality and to the retained undo
targets, timestamps and flags. A Rust test checks that retrying a
rejected ID sees the unchanged revision and can commit. Another test replays
and conflicts with a hidden multi-chunk insertion, checks the revision
is unchanged, then restores the insertion and checks every scalar ID.

The [registration history harness](registration_history.rs) combines
lookup, admission, registration and commit for any finite sequence of
borrowed TextOperation values. It starts with an empty log and map.
Each run has an insertion ID present in the log, so an unsuccessful
lookup establishes freshness for registration. At every prefix the log
contains exactly the [first eligible operation](first_success.rs) per
ID. Eligibility combines the supplied success flag for other validation
with the production scalar limit. Failed attempts can be retried.
Duplicate and conflicting deliveries cannot replace earlier records.
The final map covers precisely the inserted scalars of those records,
including their values and timestamps. A SetUndone record or an empty
replacement reserves its operation ID without adding scalars.
A Rust test exercises both cases after an insertion fails because
its anchor is missing. Once the anchor arrives, the original insertion
conflicts with the accepted record and leaves the revision unchanged.

This harness isolates registration. It stores references to records,
takes the outcome of other validation as input and omits sibling
attachment, splits, deletion marks and changes to visibility. It does
not establish that the full edit callback implements these transitions.

The [sibling comparator and insertion search](../crates/stratalith-replica/src/text/sibling.rs)
used by `UnionString::insert` order siblings by logical timestamp, writer
bytes, scalar index, operation number and sequence number. The storage
order is ascending. The traversal stack visits the last sibling first.
The [sibling order proof](sibling_order.rs) establishes transitivity,
asymmetry and equality of tied keys. Given a strictly ordered list and
stable timestamp lookup, the production binary search returns the first
position whose key does not precede the incoming key, or the list length.
Linking a fresh ID there preserves strict order and adds exactly that ID.

For a single parent, `two_deliveries` starts with empty lists and uses the
same production search and link operations for any two finite arrival
orders of the same distinct IDs. Given the same timestamp per ID, both
lists end in exactly the same order. The proof assumes correct timestamp
lookup and that both replicas identify the same siblings. Resolving the
parent and updating the run map are outside this result. A Rust test
covers all 120 permutations of five insertions around a split continuation,
checking visible text and each visible scalar ID through the real map.

The [split helper](../crates/stratalith-replica/src/text/cut.rs) uses
`element::split_text` for an interior cut.
Given the correct scalar length and a cut ID in the same insertion,
the production helper leaves exactly the prefix in the original string
and returns the suffix and both scalar lengths. For a run whose final
index fits in `u32`, `split_identity` proves that neither half straddles
the cut, both halves remain bounded and every scalar retains its value
and ID. The helper pops a one-scalar suffix directly. Otherwise equal
byte and scalar lengths imply that the cut is already a byte offset.
For mixed-width text the helper scans the prefix to find that offset.
Both paths use the verified UTF-8 boundary and decoding lemmas before
copying the two slices. A Rust test compares all 1,023 interior cuts
against UTF-8 byte boundaries for both ASCII and mixed-width runs ending
at the maximum ID.

The [element order proof](element_order.rs) establishes the BTreeMap key
laws for the production `ElementId` comparator, ordered by insertion and
then scalar index. The [run map proof](run_map.rs) assumes a well-formed
map of nonempty, nonoverlapping runs whose keys match their first IDs,
whose lengths match their text, and whose final indices fit in `u32`.
It requires the candidate from `range(..=id).next_back()` to be the
greatest key at or below the query, or absent if no such key exists.
The range iterator itself is outside the proof. Under that condition,
the [production membership check and split](../crates/stratalith-replica/src/text/run.rs)
identify the owner of a scalar and split an interior run by updating
the original entry and inserting the new right entry. The proof covers
the BTreeMap mutations, including preservation of every other entry,
both halves' timestamps and deletion sets, and the exact text and
child-list partition. It proves that the resulting run intervals remain
disjoint and cover exactly the original interval. Across the whole map,
splitting preserves both the set of represented scalar IDs and the set
of unused insertion IDs. In a valid layout, two in-bounds local offsets
give the same scalar ID exactly when both the run key and offset agree.

For a known anchor, the `split_after` harness combines these results.
The original owner key still resolves after splitting and the anchor is
its last scalar, including when the anchor already ended a run or had the
maximum index. A Rust test checks real range lookup across chunk
boundaries, deleted anchors, out-of-range IDs and an unrelated writer.

Outside the tail path, the production
[insertion helper](../crates/stratalith-replica/src/text/attach.rs)
uses one predecessor search for an anchored insertion. It takes the
candidate key and its stored length from [`predecessor`](../crates/stratalith-replica/src/text/union.rs).
Under the range contract above, a covered anchor belongs to that entry.
If the next scalar is in the same run, the helper splits there and keeps
the left key as parent. At the start of the document it uses the root
list. It looks up sibling timestamps in the actual map, finds the ordered
position, links the first key and registers all chunks. A temporary link
to the pending key is resolved before return.

The [forest invariant](attachment.rs) requires disjoint valid runs,
[strictly ordered lists with live targets](attachment_order.rs),
[one incoming root or child link per key](attachment_parent.rs) and
[an increasing rank on each edge](attachment_rank.rs). The invariant holds
after each split and on return from insertion, once all new chunks are
registered. Every key has a finite path from a root.
The proof needs a valid initial forest, a well-formed BTreeMap, a fresh
insertion ID starting at scalar zero, nonempty text of at most 2^32
scalars and a covered anchor if supplied. Each old ID keeps its
[scalar value, timestamp and deletion marks](attachment_values.rs)
even when its owner changes. The set of covered IDs grows by exactly
the inserted scalars. A Rust test traverses the actual tree after each
of six equal-timestamp insertions, including a split inside the second
chunk of an earlier insertion, and checks that it visits every key once.
A second test inserts after hidden scalars at u32::MAX and u32::MAX - 1
and checks the visible IDs before and after undoing the deletion.

The [anchored replay proof](attachment_history.rs) takes the committed
records from the registration history harness and applies the insertion
part of each record to an initially empty forest. For any finite attempt
sequence it requires each first eligible nonempty anchored replacement
to reference a scalar of an earlier first eligible record. Together with
the predecessor contract, this establishes the helper's preconditions at
every step. The final forest covers exactly the scalar IDs of the selected
records, with their original text and timestamps. The proof also derives
reachability of every key after replay. It does not execute deletion or
visibility updates, so all deletion sets in this replay remain empty.
The validation proof below covers the replacement checks separately.
The concrete range iterator and convergence of the entire tree across
different delivery orders remain open.

For an interior split, `split_children` moves the original child list
to the right run in order and leaves the right ID as the only child of
the left run. The `split_traversal` harness calls this helper and the
production `schedule` used by `UnionString::index`. With any pending
siblings, visiting the left half puts the right ID on top of the stack.
Visiting that right half restores exactly the pending sequence followed
by the original children. For equal visibility of both halves and a
representable cumulative count, the two index entries have the expected
keys and ends and preserve the original total. This local proof assumes
the map supplies those runs. A Rust test checks actual reindexing and
visible IDs for both visible and deleted parents with two children.

The [whole traversal proof](split_order.rs) starts both walks at the same
roots. Before the split key, each step visits the same run in both maps.
At that key the two new runs emit exactly the [original sequence of scalar
IDs](scalar_order.rs) and restore the same pending stack. Continuing the
walk proves equality of the complete ID sequences, including hidden
scalars and descendants. The production split and both cuts in
`deletion::isolate` preserve this equality under the predecessor contract.

The production [head index rebuild](../crates/stratalith-replica/src/text/reindex.rs)
used by `UnionString::index` clears the previous index and visits every
map key exactly once. Given a valid forest and well-formed run map, the
[stack invariant](replica_frontier.rs) relates pending keys to roots and
the children of visited runs. The loop follows the [depth-first order](replica_walk.rs)
that takes the last root first and the last child first. It looks up each
run in the map and schedules its children even if the run is hidden.
The [cumulative ends](replica_offsets.rs) count exactly the visible Unicode
scalars through each visited run, provided the total fits in `usize`.

The [visibility check](../crates/stratalith-replica/src/text/visibility.rs)
requires an active insertion and no active operation in the run's deletion
set. The proof covers the actual `BTreeSet` iterator and `any` call.
Run validity includes well-formed deletion sets. With a well-formed
[undo map](../crates/stratalith-replica/src/undo.rs), `is_undone` returns
the [stored flag](../crates/stratalith-crdt/src/lww_register.rs) or false
for an absent group. The empty constructor initializes a well-formed map
with no retained writes. The production register merge retains the
greater timestamp, accepts an equal value at an equal timestamp and
rejects unequal values at an equal timestamp without changing the register.
This contract uses the supplied Rust comparison and equality specifications.
For the replica, [timestamp ordering](undo_order.rs) is lexicographic by
logical time, then operation ID. The proof connects this ordering to
the tuple comparator and proves totality and transitivity.

The [membership update](../crates/stratalith-replica/src/text/membership.rs)
calls `set_undone` for each target, including duplicates. It leaves all
other groups unchanged. A retained redo stores its timestamp even though
the group is active. An older undo cannot hide the group again. The
[loop invariant](undo_update.rs) describes the exact successful prefix
if a timestamp conflict occurs. Earlier writes to other targets persist.
The [log proof](undo_log.rs) excludes this error for a fresh operation ID
when the initial map represents the committed records.

For a finite record sequence, [reconstruction](undo_history.rs) proves
that each retained write occurred in the sequence and no later timestamp
was issued for that group. Each group without a write remains absent.
The proof allows repeated writes and targets that have no corresponding
insertion yet. It requires consistent undo flags for equal timestamps
including the operation ID. A log with an exact ID index establishes
that property for every prefix. [Agreement](undo_agreement.rs) shows
that any two consistent sequences with the same set of writes per group
produce the same timestamps and flags. On a shared valid forest this
gives [identical visible IDs and text](undo_render.rs). The comparison
calls the production index rebuild and rendering functions and requires
a well-formed run map and a covering set of scalar IDs of size at most
`usize::MAX`. Convergence of independently built forests is still open.

The [live update](../crates/stratalith-replica/src/text/state.rs) used by
`TextReplica::apply` for `SetUndone` calls `try_record_with`. The proof
follows the actual callback, target updates, full index rebuild, record
clone and commit. It requires a valid forest with the same size bound,
a well-formed run map, an exact record index, a well-formed undo map
representing the log, and a correct initial cache. A fresh ID succeeds
and preserves [these invariants](undo_live.rs) without changing the runs
or roots. Duplicate or conflicting IDs preserve the entire log and state.
The result distinguishes an exact retry from conflicting reuse.

The [finite replay proof](undo_replay.rs) allows arbitrary sequences
of such requests after the initial state. The [prediction](undo_forecast.rs)
keeps only the first occurrence of each ID absent from the initial log.
The final records agree in length, order, IDs, timestamps, target lists
and flags. The cache yields exactly the [predicted text](undo_output.rs)
from the initial forest, with both insertions and deletion marks governed
by the winning flags. This proof covers selective undo and redo in the
replica. Interleaving new replacements with these requests, editor command
grouping and synchronization still require separate proofs.

For a saved prefix, [historical selection](../crates/stratalith-replica/src/text/historical.rs)
replays the groups and builds a set containing exactly the replacement
IDs observed in the prefix and active there. A run appears if its
insertion is in that set and none of its deletion marks are. The
[historical renderer](../crates/stratalith-replica/src/text/past_text.rs)
uses the keys from the head traversal, ignoring the head's cumulative
ends. The [snapshot proof](undo_snapshot.rs) takes an in-range prefix
of an indexed log and a shared valid forest with the map and size
conditions above. Rebuilding the head index with any well-formed undo
map and reading the prefix produces exactly the concatenation of the
selected runs in depth-first order. This result is relative to the
supplied forest.

The [saved revision proof](undo_saved.rs) adds a correspondence condition.
The initial log must contain a replacement for each insertion ID and
each deletion mark in the forest. Under this condition and the live
update invariants, the initial head text equals the text obtained by
reading its saved prefix after any finite sequence of selective undo
and redo attempts. The proof uses the original prefix length. Checking
the revision handle's origin, deriving the correspondence condition from
arbitrary replacements and proving historical edit targeting and deltas
remain open.

Rust regressions exercise reordered multi-target updates with repeated
targets, both timestamp tie-breaking and stale delivery, undo preceding
the target, and redoing a deletion while its anchor is hidden. They
also check that descendants stay visible and an earlier saved revision
still renders its original contents.

For the current revision, [`TextRevision::text`](../crates/stratalith-replica/src/text/revision.rs)
uses the same cumulative ends as point lookup. The production `head_text`
loop skips repeated ends and appends the stored text of each other run.
The [visible ID proof](scalar_index.rs) filters the complete ID sequence
by visibility and relates every remaining position to the lookup relation.
The [rendering proof](scalar_render.rs) shows that at every such position
the output contains the Unicode scalar of the corresponding ID. The
[read harness](head_query.rs) rebuilds the index before calling `head_text`.
It requires a valid forest, well-formed run and undo maps and a visible
scalar count that fits in `usize`. The proof also applies to a cached
index satisfying the same key order and cumulative counts.

The production [tail path](../crates/stratalith-replica/src/text/tail.rs)
reads the final key from that cache. Its [traversal proof](tail_walk.rs)
shows that the last run has no children. For an empty traversal the root
list is empty too. The path accepts precisely an empty deletion list and
an anchor at the final scalar of that run, or no anchor for the empty
tree. Rejection leaves the map, roots and index intact. An accepted empty
input changes none of them. For nonempty input the path attaches directly
to the final run or the empty root list. The [new chain](tail_chain.rs)
follows the entire original traversal in input order, including a short
last chunk whenever the scalar count is not divisible by 1,024.

The [registration loop](../crates/stratalith-replica/src/text/run.rs)
records each new chunk in the index as it stores it. The
[loop invariant](tail_record.rs) covers the original prefix, the new
chunk IDs and the end of every visible interval. The [index proof](tail_index.rs)
combines this with [per-run counts](tail_rows.rs) to establish the same
key order and cumulative ends as a complete traversal. The
[rendered text](tail_render.rs) gains exactly the inserted scalars
when the operation is active and stays unchanged when it is undone.
This path requires a valid forest, well-formed run and undo maps, and a
correct initial index for those maps. Accepted input requires a fresh
insertion ID, at most 2^32 scalars and a resulting visible count that
fits in `usize`. The tail update itself uses no range iterator.

The [sequence comparison](tail_history.rs) builds the initial index with
`reindex::head` on any such forest. It applies any finite sequence of
nonempty insertions with distinct fresh IDs, no deletions and a fixed
undo map. The first anchor must name the tree end as above. Each later
anchor names the final ID of the previous insertion, even when hidden.
The [final ID proof](tail_site.rs) establishes the next attachment site.
Given the per-insertion bound and a representable final visible count,
each call succeeds and preserves the forest and index. At the end the
incremental index equals the actual rebuilt index entry for entry.
The string read from the incremental index equals the initial rendering
followed by all active inputs in order. This comparison starts with
admitted records. It does not cover validation, changes to the undo map
between insertions or arbitrary interleavings with other replacements.

The production [replacement validator](../crates/stratalith-replica/src/text/admission.rs)
is shared by preflight and application. It returns the effective insertion
anchor, dropping it when the input is empty. The first failure determines
the error. The scalar bound takes priority, then the effective anchor,
then deletion spans in order. A reversed span fails at its first ID.
Otherwise the validator checks the first endpoint and then the last.
An absent ID from the operation itself or a known operation is invalid.
An absent ID from any other insertion is a missing dependency. Presence
includes hidden IDs.

For a vacant node, [`TextReplica::validate_initial`](../crates/stratalith-replica/src/text/validation.rs)
rejects undo records in a document text edit. It accepts a replacement
exactly when there are no deletions, there are at most 2^32 scalars and
either the anchor is absent or the inserted string is empty. The
standalone text replica also permits an undo record before its target.
[`TextReplica::from_first`](../crates/stratalith-replica/src/text/first.rs)
and the first-record branch of `apply` share the same recording function.
It preserves a pristine replica on validation error and records exactly
the supplied operation on success, including an ignored anchor.
[Replica regressions](../crates/stratalith-replica/tests/first.rs) check
error precedence, retries and out-of-order undo.

The [validation harness](admission_check.rs) supplies the production
`run::covers` and `record_index::lookup` calls to the validator. It
requires a well-formed run map with a valid layout, a valid history
index and the predecessor contract on each query, including misses.
It proves the exact decision and error, and characterizes success by the
size bound, anchor coverage and ordered spans with covered endpoints.
When the [history and map agree](admission_lookup.rs) on all scalar IDs,
checking both endpoints of an ordered span is [equivalent to checking
every ID](admission_spans.rs) in its expansion. The intermediate IDs
belong to the same insertion, even if it has since been split or hidden.

The [prepared request](admission_prepared.rs) proof rebuilds the current
index and prepares a replacement for an arbitrary pair of offsets.
Preparation succeeds exactly for ordered ranges inside the visible text.
Every expanded deletion ID and any preceding anchor exist in that forest.
Passing this request to validation succeeds exactly when the input has
at most 2^32 scalars. This direction needs no history agreement or fresh
operation ID. This reference check is separate from the log's duplicate
and conflict decisions. The proof requires a valid forest,
well-formed run and undo maps, a representable visible length and the
same lookup contracts as above.

The [record check](admission_record.rs) uses `apply_new` to distinguish
a duplicate from conflicting reuse of an ID. Only a fresh ID reaches
the validator. For an individual [tail attempt](admission_tail.rs),
rejection, duplicate delivery and conflict leave the run map, roots,
cached order, records and record index unchanged. A successful new
operation must be a nonempty tail insertion without deletions and its
visible count must fit in `usize`. The proof derives freshness from the
history, performs the production incremental update and commits the
record. The [log invariant](admission_log.rs) preserves the mapping from
IDs to record positions, earlier insertion of every effective anchor,
and exact coverage of inserted scalars.

The [replay proof](admission_replay.rs) starts with an empty log, forest
and index and allows any finite sequence of replacement attempts,
including failed attempts, retries, duplicates and conflicts. An
[independent prediction](admission_plan.rs) uses earlier accepted records
to check references, including all expanded deletion IDs. Each new
replacement this prediction accepts must insert nonempty text at the
current tree end with no deletions. It may follow an invisible insertion.
Given a fixed well-formed undo map, the predecessor contract and a final
visible count that fits in `usize`, the committed records and the text read
from the actual incremental index agree with the prediction. There is no
input flag for validation success. The harness borrows records and calls
the production validation, mutation and history helpers in sequence.
The separate log proof covers record cloning and `OperationLog::try_record`.
Their composition with this replacement callback, revision handles,
general replacements and undo-map writes interleaved with these attempts
remain open.

Rust tests exercise failure order for multiple bad references, a reversed
span, missing operations, self-references and known operations with no
text. They check unchanged history and revision after failure, a retry
with the same ID after a hidden multi-chunk insertion, and deletion with
an ignored anchor but a checked final endpoint.

The [lookup proof](replica_lookup.rs) gives each visible scalar ID a
unique position and each visible position a unique ID. After a full
rebuild, [`query`](replica_queries.rs) calls the production point lookup
and replacement preparation. Point lookup succeeds exactly below the
visible length. Replacement accepts exactly ordered half-open ranges
within that length. Its expanded deletion IDs occur in visible order
without duplicates. The preceding anchor, when present, is outside
that sequence. The inserted text is unchanged.

In the reverse direction, [`inverse`](replica_queries.rs) rebuilds the
index and calls the same [range scan](../crates/stratalith-replica/src/text/range_lookup.rs)
as `TextReplica::visible_range_of`. The scan checks the visible rows using
their cumulative lengths. Among hidden rows from the queried insertion,
it checks the first eligible candidate immediately. If that misses,
it remembers the greatest starting scalar index at or below the query.
When the scan finishes without a match, it checks that candidate's
stored length if present. Disjoint intervals rule out any other owner.
This takes one pass over the cached rows and at most two keyed reads
from the run map. An unknown ID now requires scanning all rows, even
when its insertion is absent. The previous predecessor lookup could
reject such an ID in logarithmic time.
The proof needs no assumption about a predecessor iterator.

The `from_rows` lemma relates the result to the scalar count preceding
the owning run in traversal order. An uncovered ID yields `None`.
A hidden ID yields an empty range at that count. A visible ID yields
a one-scalar range whose start resolves back to that ID.
A Rust regression test checks the concrete search and index
through seven states with overlapping deletions, undo and redo, including
visible children of a hidden parent and a fully hidden document.

The [size proof](replica_capacity.rs) bounds the visible length by the
size of any set covering the stored IDs. In `prepare_after_replay` it
suffices for all attempted insertions together to fit in `usize` scalars,
counting retries and rejected attempts. After the insertion-only replay
above, every returned point, anchor and deletion ID belongs to a selected
insertion that is active in the supplied undo map, and its scalar index
is in bounds. This bound does not guarantee allocation success. Applying
deletion marks during replay, updating undo state and the enclosing
replica control flow remain outside the proof.

For a valid list of inclusive deletion spans and a valid new span,
`ElementSpan::push` preserves the exact expanded ID sequence. The result
expands to the old sequence followed by the incoming IDs, including
their insertion identities and order. Combining adjacent spans therefore
cannot include a gap or a concurrent insertion. Both current and past
revision targeting use `visible::push_overlap`. For a bounded run and
an ordered deletion range it appends exactly the IDs in their intersection,
leaving the sequence unchanged for empty intersections.

For the current revision, the production `visible::head_spans` loop
accepts exactly ordered ranges ending at or before the visible length.
Its expanded output has one ID per selected scalar, in order, even across
hidden runs. The `deletion` harness builds the index from bounded runs
whose visible total fits in `usize`, discharges the loop preconditions
and compares any selected offset or the preceding anchor with independent
point lookup. This uses the index key as the first ID of each run.

Given the [live invariant](undo_live.rs), the [public replica methods](../crates/stratalith-replica/src/text/replica.rs)
return the text and length of the visible scalar sequence. The
[index correspondence](first_view.rs) identifies the element returned by
`element_at` at every in-range offset, and the exact ordered ID subsequence
expanded from `element_spans` or `prepare_replace`. An offset at the end
has no element. A range ending there is valid if ordered. Either range
method returns `None` exactly for a reversed or out-of-bounds range.
The prepared anchor is absent at zero and otherwise equals the preceding
visible ID. The same invariant supplies the cached row conditions for
`visible_range_of`. The [reverse lookup proof](first_view.rs) uses
`from_rows` to show that every visible ID at offset `i` maps to
`i..i+1` and every observed hidden ID maps to its exact empty range.

The current-revision branch of `TextRevision::prepare_replace` calls
`visible::head_replace`. It returns a `TextEdit::Replace` with the input
unchanged, the exact deletion spans by expansion, and the ID at the
preceding visible offset (or no anchor at zero). This also holds for
an empty deletion range. For a partial code-block splice, `splice_request`
connects the editor request and staged text to that production method.
It requires a valid replica index whose visible length matches the block.
The caller harness `splice_from_runs` discharges both conditions using
`materialize` and `build_index`. It relates every index entry to its
input run key and cumulative visible scalar count, and proves the staged
block content, anchor and expanded deletion range together. It also
preserves the staged document shape and next node ID. The staged caret
is collapsed at the start offset plus the inserted scalar count, with
upstream affinity on insertion and the start affinity on deletion alone.
It requires
aligned runs, representable run IDs and equality between the rendered
input and the initial editor block. For ordered offsets within that
text, the proof derives both cursor bounds from the scalar count and
the single-step traversal of the atomic code block.
This splice harness takes its aligned inputs separately from the current
revision's run map. The end insertion below derives the aligned inputs
from the actual map. Synchronization, historical edit targeting and
general nonempty replacement remain open.

Both splice harnesses also establish that each deletion span has ordered
endpoints. For any such span, `deletion_cuts` checks the production
`last_id` and `successor` used by `UnionString::delete`. There is no
successor at `u32::MAX`. Given a bounded run that crosses neither split
point, its key lies in the inclusive ID interval exactly when an arbitrary
scalar in the run belongs to the expanded span. This excludes other
insertions. This local proof models interval membership by insertion
equality and character bounds.

The production [deletion helpers](../crates/stratalith-replica/src/text/deletion.rs)
establish the split conditions for the whole map. Given the predecessor
contract for each search, `isolate` splits before the first scalar and
after the last, searching the updated map for the second cut. A missing
cut ID leaves the map unchanged. Each split preserves the forest, scalar
IDs, values, timestamps and previous deletion sets. The [range proof](mark_bounds.rs)
uses the actual key ordering. For every stored scalar, its run key lies
in the inclusive map range exactly when the expanded span contains that
scalar ID. This also covers a span ending at the maximum scalar index.

`mark` inserts the operation into the run's deletion set. Its contract
covers the production `BTreeSet::insert`, including repeated marks, and
preserves every other run field. Given this contract on each entry in
the inclusive range, unchanged entries elsewhere and unchanged map keys,
the [structural proof](mark_frame.rs) preserves the forest and the
post-split traversal order. The [scalar proof](mark_effect.rs) relates
the result to the original map before splitting. Each scalar retains
its ID, value and insertion timestamp. Only targeted IDs gain the mark.
For any finite sequence of spans with this effect and one operation ID,
the same result holds for their concatenated expansion, including overlaps
and duplicates. Under a fixed undo map a previously visible scalar
becomes hidden exactly when it is targeted and that operation is active.
Previously hidden scalars stay hidden.

This composition is conditional on `BTreeMap::range_mut` visiting and
updating the specified entries. The concrete range iterator and enclosing
loop remain unverified. A Rust test exercises multibyte text at the ID
limit, including neighboring insertions with the same character indices.
Another checks exact marks and visible IDs for all 100 ordered pairs of
nonempty spans in a four-scalar insertion with a concurrent child.
It repeats the first deletion after each pair.

For a valid forest, [the set of visible scalar IDs](replica_population.rs)
is finite and its size equals the cumulative count in a full rebuild.
The [deletion request proof](mark_query.rs) starts with that rebuild
and prepares an empty-text replacement for any range. It takes a
sequence of maps beginning with the original map, one transition per
returned span with the scalar effect above, and a final valid forest
with the original roots. Under the same undo map, an active deletion
removes exactly the selected visible IDs and reduces the count by
`end - start`. An undone deletion leaves the visible set and count
unchanged. In both cases any preceding anchor remains visible and
the next rebuild's count fits in `usize`.

The stronger [transition condition](mark_path.rs) requires each span's
intermediate map to satisfy the production split postcondition and
its final map to satisfy the pointwise range update above. Starting with
a valid forest, these transitions preserve the forest and the order of
all stored scalar IDs. They imply the per-span scalar effects used in
the count proof. [Filtering](scalar_filter.rs) by the new visible set
then gives the [original ID prefix and suffix](mark_order.rs) in order.
The [scalar values](scalar_text.rs) agree even when a split changed
which run owns an ID.

The [comparison harness](head_query.rs) renders two well-formed maps
with valid forests, common roots, representable visible counts and a
shared well-formed undo map. It prepares a deletion on the first map.
If the second map follows the returned spans under that transition
condition, its rendered string equals the first string's prefix before
`start` followed by the suffix from `end`. An undone operation leaves
the entire string unchanged. This comparison still depends on the
concrete range iteration behaving as specified. It does not cover
replacement with nonempty input. A Rust test deletes across a chunk
boundary and a concurrent insertion with a hidden sibling. It checks
the complete ID sequence and compares the head string with a separate
walk using the deletion and undo flags before deletion, after deletion,
after undo and after redo.

For an [insertion at the end of a code block](tail_editor.rs),
`direct_append` starts with a sound document and a valid replica forest
whose current text equals the block. The final run must be visible.
The cursor offset equals the block length and either affinity is allowed.
The run and undo maps must be well formed. The input has a fresh
insertion ID and between one and 2^32 scalars. The proof rebuilds the
index, renders the body and stages the editor request. It derives
the original count from the cursor offset and the resulting count
bound from the staged caret. The [anchor proof](tail_request.rs) checks
the exact preceding ID and empty deletion list. The [application
harness](tail_query.rs) passes the generated edit to the production tail
path and reads the updated text from the incremental index. The result
equals the staged code block for an active insertion and the original
block for an undone one. Staging preserves the tree shape and next node
ID and places the collapsed upstream caret just after the input.
This comparison excludes empty blocks, hidden tree ends, admission to
the log and propagation to other replicas.

For a [partial deletion in a code block](transactions.rs),
`direct_deletion` starts with a sound document, ordered endpoints in the
same code block, a valid replica forest and well-formed run and undo
maps. The initial visible count must fit in `usize` and the visible text
must agree with the block. The proof rebuilds the head index, renders
the block and uses the range and empty input returned by the editor's
direct splice. Staging preserves the tree shape and next node ID and
collapses the selection at the start, including its affinity. Under the
transition condition above, the final replica forest is valid and the
new visible count fits in `usize`. Its text equals the staged block
when the deletion is active, or the original block if it is already
undone. This comparison excludes whole-block replacement. It does not
prove operation admission or propagation to other replicas.

A Rust test checks the anchor and expanded production spans against
flattened scalar positions for several small layouts. It also checks empty ranges,
reversed ranges and out-of-bounds ends.

Engine regression tests check forward, backward and collapsed selections
with opposite affinities through insertion, Undo and Redo. For partial
deletion across a 1,024-scalar chunk boundary they check both selection
directions and both start affinities. Undo restores the original range
and text. Redo returns to the collapsed start and the shortened block.
An end-insertion test appends 2,049 mixed-width scalars from each
affinity, checks text and caret after undo and redo, then undoes again
and types at the visible end while the old insertion remains hidden.
It also checks the next undo. These are regression tests. The complete
history command path remains outside the proof.

The production [transaction dispatch](../crates/stratalith-document/src/transaction/dispatch.rs)
is shared with Verus. For a sound document and a `code_batch`,
`Transaction::stage` succeeds exactly when offsets and wrap targets
are valid and there are enough IDs for the requested wraps.
`Transaction::apply` additionally checks any supplied selection.
Its contract requires a checkable selection if present. On rejection
it preserves the document and any supplied selection, including when
a later wrap runs out of IDs. On success it proves
selection mapping and validity. Both paths establish `code_result`,
`exact_result` and the exact next ID for successful results. The public
`ChangeSet::changes` accessor exposes the same ordered records.

For one replacement of a live code block in a sound document, with both
scalar lengths fitting in `usize`, [`direct_preview`](transactions.rs)
calls both generic methods with identical edits and no selection. It proves
that both succeed and agree on the tree, node values, next ID and ordered
change records. The in-place path uses the original document as the
pre-write witness without cloning it at runtime. A Rust regression test
also compares the public methods with and without a selection across
64 pairs of sample strings.

[`direct_batch_preview`](transactions.rs) extends this comparison to any
finite `code_batch` on a sound document, including cases where a later
wrap runs out of IDs. For wrap-only batches with a valid selection,
[`preview_agreement`](exhaustion_run.rs) also exposes the success criterion
and the results of both calls in its postcondition. If there is a live code block, its
history determines the record sequence. Without
one, every edit in the batch must be a quote or list wrap. Both paths
produce empty change logs on successful wrap-only batches, including the
empty batch, and application preserves any supplied selection even when
the tree changes. For identical edits, application
succeeds exactly when staging succeeds and any supplied selection is valid
(the selection must be checkable). Rejection leaves the document unchanged.
On success the two paths agree on the ordered records, next ID, tree and
node values, including fresh quote and list nodes. This compares success
and rejection, without equating error payloads.

The same dispatch methods and comparison also cover `plain::batch` on
a sound document. Direct insertions consume no IDs, so the caller needs
no extra ID space. Staging succeeds exactly when each insertion fits the
text at that step. Application additionally requires a valid selection
if supplied. On success both paths expose the same ordered records and
agree on the leaf ID, text and metadata of every initially plain block.
The inductive `plain::frame_prefix` proof preserves roots, node IDs,
parent links and child order at every successful prefix. Only the direct
leaves of initially plain blocks can change value. Combining this with
the predicted text, `direct_plain_agreement` proves that staging and
application agree on the entire tree and all node values. Text and inline
code are compared by Unicode scalar sequence within the same node kind.
Code blocks also require equal language metadata.
The downstream end of inline code, where insertion can create a sibling,
remains excluded.

The [public transaction proofs](#public-transaction-api) cover construction
and dispatch. [Error conversions](../crates/stratalith-document/src/document/handler.rs)
are verified separately. The comparison establishes agreement on rejection
without comparing error payloads.

The production [mapping methods](../crates/stratalith-document/src/transaction/mapping.rs)
`ChangeSet::map_selection` and `get_position_after_edits` preserve the
internal mapping result under the same arithmetic preconditions as the
underlying remapping routines. The production `From` implementations
wrap and unwrap the exact block ID, offset and affinity. The callers
exercise `BeforeEditPosition::from` and the corresponding `Into` conversion
on success. When an endpoint loses its destination,
the public error is `NoCursorPosition` with the stranded block ID. Anchor
mapping precedes focus mapping. For successful `code_batch` and `plain::batch`
calls, `mixed::maps` holds for the returned records. Given this
property and two initially in-bounds endpoints, `map_saved` proves both
public APIs succeed, agree on each endpoint and return positions in bounds
in the resulting document. A Rust regression checks both affinities after
a Unicode replacement and a hard break. Another checks the public errors
after removing the last text block. For [structural batches](#positions-across-structural-transactions),
`preview_structural` uses `structural_positions::mapped`. The destination
may change blocks, and a successful preview can leave no cursor destination.

A regression test compares direct and staged replacement results and position
mapping across both affinities on nested Unicode text. Another compares
selected replacements with preview results for visible and hidden text,
including selections spanning two blocks distinct from the edited block. It
checks each unaffected endpoint independently and tests rejection of invalid offsets.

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
