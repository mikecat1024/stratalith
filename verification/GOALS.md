# Stratalith verification goals

**Status — open.** Stratalith is a cross-platform engine for block editors.
The ordered Document Tree is the source of truth. Native and WebAssembly
share the Rust editor. Markdown is one optional import and export adapter.
The [proof inventory](README.md) describes the smaller claims that Verus
currently checks and the conditions they require.

## Integration theorem

Fix a resource model `R`. A logical editor state includes the ordered tree,
the live ID map and issuance state, directional selection, history and
collaboration state. It includes the correspondence between local IDs,
replica IDs and any retained endpoints. The following are targets for the
production API. A declaration here carries no proof credit.

```text
EditorInvariant(S) =
    ValidDocument(S.document)
  ∧ ValidArena(S.arena)
  ∧ ValidTree(S.document, S.arena)
  ∧ ValidSelection(S.document, S.selection)
  ∧ ValidHistory(S.history, S)
  ∧ ValidCollaborationState(S.collaboration, S)

EditorInvariant(S) ∧ ValidOperation(S, op)
  ⇒ EditorInvariant(Execute(S, op).state)
     ∧ StepSpec(S, op, Execute(S, op))

EditorInvariant(S) ⇒
  ∀ finite O, ∀ i ∈ [0, length(O)],
    EditorInvariant(Execute(S, O[..i]).state)
    ∧ CorrectSemantics(S, O[..i], Execute(S, O[..i]))
```

`ValidOperation` describes inputs in terms of the previous state and the
command contract. Include invalid requests in the sequence theorem through
an explicit rejection branch. A rejected request produces the specified
error and leaves the live state intact. Apply the same rule to an exceeded
resource limit. A legal in-budget edit whose specified result changes the
tree must succeed with that change. A no-op requires a semantic reason.

Define `StepSpec` on ordered, attributed trees, scalar sequences and ordered
events. Describe both what changes and which subtrees, identities, attributes
and endpoints survive. Include return values, errors, changes and history.
`CorrectSemantics` relates the execution trace to successive independent
steps with these results, including failed requests. Defining it by running
the implementation again would make the criterion circular.

Prove the empty prefix by identity, and prove initialization separately
for constructors, imported states and restored snapshots. In the induction
step use the preceding prefix's invariant and the next input to prove every
callee precondition, use its postcondition to derive the operation result,
then extend the trace by exactly that result. The theorem quantifies over
every valid starting state, including states beyond the default paragraph.
No fixed command count, nesting limit or enumerated corpus establishes it.

## P0 — editor core and persistence

### Document and identity

A document is a finite ordered forest under a virtual root. Each live ID
occurs exactly once, with exactly the parent and ordered children recorded
by the links. Roots have no parent. Every node is reachable. An increasing
rank on edges excludes cycles. Enforce each node kind's placement, allowed
children and attribute rules, including links. A new block kind must extend
these rules, editing semantics, observation and snapshot encoding.

Fresh IDs must differ from every previously issued ID in the same session.
Deletion invalidates an ID. A history restore must establish provenance
before restoring a retired logical identity. A stale handle must never
identify unrelated content. The current [store](../crates/stratalith-document/src/document/store.rs)
uses a monotonically increasing u64 and a map without a free list. Commit
`fa60ef2` retired the old core's generational slots when local edits, remote
operations and selective undo moved to the shared document transaction path.
A normal transaction can move a live node within its own batch. It must
refuse any previously issued ID already absent when the batch starts.
The last fresh ID is `u64::MAX - 1`. At the limit, operations that need
another ID must fail atomically. Operations on existing identities must
remain possible, including moves, text updates and authorized restores.
A replica may restore a hidden node only through its original shared key.
The [current mapping](README.md#local-ids-and-shared-keys) must pair
each visible node with the intended shared key in both directions.
Repeated pairs must succeed unchanged. Conflicts must leave both indexes
intact. Seed the [projection](README.md#node-identity-across-revisions)
with exactly the live pairs, then retain each assignment for the life
of the session. Prove that each published revision updates the allocator
and live maps consistently with the tree. For a reusable-slot arena,
also prove that free entries are unique, exactly cover reusable vacant
slots, never overlap live slots and never wrap an old generation into use.

### Positions, commands and transactions

A text position identifies a live text block and a scalar boundary from
zero through the cursor width, inclusive. Define the width by the projected
cursor content of a node. Text and code contribute their scalars, breaks
one LF, images and inline HTML one object marker, and other containers the
ordered concatenation of exposed children. At a shared boundary use the
upstream side for the preceding content and downstream for the following
content. In document order take the first exposed leaf containing the
offset, including its end for upstream. If none accepts the in-range
offset, take the last leaf's end, or the block at zero when it has no
leaves. This specifies the tie break for adjacent empty leaves. Prove resolution
and block-to-node correspondence in both directions, including affinity.
Reject invalid, hidden or foreign endpoints. Range ordering uses document
order and offset, retaining the original anchor and focus independently.
A blockless tree remains a valid document. Specify the absent caret or the
explicit creation of an initial editable block when opening such a tree.
The current editor constructor requires a selectable block.

| Public entry | Required result for a valid starting state |
| --- | --- |
| `EditorEngine::new`, `EditorView::track_selection`, `resolve_selection`, `set_selection` | Establish the invariant from a valid document and endpoints. Resolve owned anchors, preserve direction and reject invalid inputs without changing state. |
| `Document::unissued_node_ids` | Preview precisely the remaining IDs in order, excluding `u64::MAX`, without advancing the allocator. |
| `Document::previously_issued`, `node` | Distinguish issuance from current membership, including while a node is hidden. |
| `TextBlock::new`, `node`, `cursor_len` | Borrow the requested live paragraph, heading or code block and measure its projected cursor content. Distinguish a missing ID from a live node of another kind. |
| `TextReplica::element_at`, `visible_range_of` | Map each in-range offset to its scalar ID and that ID back to the corresponding one-unit range. A hidden ID occupies an empty range after the visible scalars preceding its run. Unknown IDs and out-of-range offsets return `None`. |
| `NodeIdMap::new`, `default`, `get`, `insert` | Start empty. Use document-local IDs for exact lookup and replacement. Return any previous value and preserve all other entries. |
| `Transaction::new` | Preserve the complete finite input sequence in iteration order, including repeated edits and the empty sequence. |
| [`Transaction::stage_nodes`](README.md#previewing-node-edits) | Preview a sequence of node insertions, removals and node text replacements without modifying the source. Reject any other variant with `IncompatibleBlockContents` before staging. Return the staged tree and ordered changes on success. |
| `Transaction::stage`, `apply` | Apply edits in sequence to private state. Publish a complete transition once, or preserve document, ID state, selection and history exactly on failure. A preview leaves the source unchanged. |
| `ProjectedDocument::new`, `Deref`, `assigned`, `apply` | Bind exactly the live IDs at initialization. Expose the current tree read-only. Retain historical assignments during hiding and undo. Reject collisions and unsupported edits. Publish new bindings only when the tree transition succeeds. |
| `ProjectedDocument::stage`, `ProjectionStage::view`, `apply`, `commit`, `discard` | Copy all assignments, including hidden nodes. Each successful application updates only the private candidate. Commit publishes that candidate once. Discard preserves the entire owner. A compound command must discard on its first failure. |
| `ChangeSet::map_selection`, `get_position_after_edits` | The emitted records describe exactly the document's coordinate changes. For any valid initial position, composing the maps gives the specified destination or the precise loss of a destination. Derive every length bound from actual edits. |
| `EditorEngine::execute` | Return the ordered committed operations for the dispatch selection and time. Preserve the frame outside each edit, place the caret correctly and update history and the replica consistently. Include every command, combination, repetition, failure and no-op. |

For insertion and replacement, splice the requested content between the
surviving prefix and suffix of the ordered target. Paste inserts the fragment
with its internal order and attributes. Backspace and Delete remove the
range or the corresponding adjacent unit and use their distinct join and
unwrap rules at boundaries. Enter splits the block or inserts a code newline.
Hard break has separate code-block and inline cases. Indent and outdent
relocate the focused item while preserving sibling order. Specify empty
ranges, URL linking, marker shortcuts and cross-block cases separately.
Check the [command list](../crates/stratalith-core/src/engine/command.rs)
and all low-level [edit variants](../crates/stratalith-document/src/command.rs)
when extending this specification. These outlines still need complete case
relations and refinements.

For the [first text child](README.md#first-text-child-in-a-nested-block)
of a paragraph or heading at any valid depth, [staging](leaf_run.rs)
derives zero offsets for any valid target span within that block. It
requires a sound tree, an available ID, nonempty input and the
[scalar width bound](structural_width.rs). The proof connects input
planning to the production `EditStep`, exact tree change, upstream
caret, suffix and optional typing time in nanoseconds. It also checks
mapping of any valid observer span and reservation for this single
step, including clock exhaustion. Both results concern the insertion
prefix before any optional shortcut.

### History and equivalence

For an undoable group `G`, require `Undo(Execute(S, G)) ≡edit S`. For an
undoable state with a corresponding redo, require `Redo(Undo(S)) ≡edit S`.
Compare ordered content, attributes, structure, surviving logical identities
and directional selection. Check the changed history stacks and replica log
against separate transition rules. Monotone counters, generation advances
and new compensating events may differ only when they preserve handle safety
and subsequent specified behavior. Rejection uses stronger equality of all
live state, including history, allocation state and synchronization metadata.

Prove chronological grouping, restoration of pre- and post-edit selections,
the 500 ms consecutive typing rule and its boundaries, group breaks, redo
invalidation by a new committed edit and preservation of both stacks on
failure or no-op. For concurrent changes compare against the merged state
with only the local group's effect withdrawn or reapplied.

The [local trace](history_trace.rs) uses a narrower observation consisting
of the stored selection, ordered groups, undo boundary, grouping flag and
logical clock. At every prefix, group selections belong to the session and
the retained operation times increase strictly, including on the redo side.
[Replaying a recorded group](history_cycle.rs) closes the group and advances
the clock on each successful replay. The [replica cycle](document_cycle.rs)
adds document-level flag updates and [per-node text restoration](document_render.rs)
for a linked group with known dependencies and insertion and deletion
provenance.

For [staged commands](README.md#history-publication-for-staged-commands)
submission reserves one ID per final step. The step loop passes the
previous preview and its returned keys to the next write. Publication
uses the host dispatch and successive result handles in order, including
each step's typing time. With the session, capacity and callback
conditions, [each prefix](publication_order.rs) preserves local history
order and ownership. An empty batch or any submission error preserves
history, selection and clock, including after a successful private
prefix. The concrete transaction still has to establish the callback
conditions and recovery of the document and replica.

The [conversion harness](conversion_batch.rs) supplies an intermediate
selection and the second write's outcome for two steps. It covers a
rejected second write and an accepted untimed conversion after an
optionally timed first step. The [successful cycle](conversion_cycle.rs)
checks that only the conversion group is undone and redone, restoring
the intermediate and converted handles in turn. Acknowledgements check
the replay requests. Proving shortcut construction, replica acceptance,
handle resolution and tree restoration for this cycle remains open.

For a [first text insertion](first_insert.rs) into the initial empty
paragraph, the [local trace](first_local.rs) captures and resolves
the initial selection. It uses the resolved span as dispatch, target
and observer in the [first-child proof](leaf_run.rs).
The [patch builder](../crates/stratalith-core/src/collaboration/tree/initial_patch.rs)
checks both suffix blocks against the empty paragraph and its staged
successor, binds the leaf to the built-in text key and produces
three edits with the first issued ID and no dependencies. The
trace compares the resulting publication with that preview.
[`first_group::begin`](first_group.rs) uses the production history
publication helper to record both [selection handles](first_handles.rs).
The saved result can be the computed upstream caret or an explicit
valid span. At every bounded Undo and Redo prefix the tree, bindings,
change records, resolved selection, writer head and clock agree with
the single group's state. Repeated unavailable commands preserve it.
For the current selection a proposed next timestamp extends this
group exactly while every request so far has been Redo and both
timestamps exist with a gap of 0 through 500,000,000 ns. A successful
Undo closes the group even if Redo subsequently restores its text.
The [input bounds](README.md#saved-selections-for-the-first-local-group)
cover scalar IDs, clock capacity and optional draft storage.

General `≡edit` still requires a proof from the public command through
dispatch, suffix relocation, arbitrary patch preparation, publication
and recovery. Include grouping across further inputs, restoring trees
across multiple groups, interleaved selection changes and concurrent edits.

### Snapshot

`Restore(Snapshot(D)) ≡draft D` for every persistable valid document. Define
persistability by the schema and resource bounds before encoding. Compare
the entire ordered tree by a root- and edge-preserving bijection, with exact
node kinds, attributes, strings, empty nodes, decoration boundaries and
child order. For editor drafts also compare anchor, focus, offsets and both
affinities under that bijection. The same bijection must map each resolved
node and preserve its local offset. Adjacent empty paragraphs, empty headings,
intermediate edits and custom blocks do not need Markdown encodings.

`binary::encode` and `binary::decode` handle the tree, including the empty
forest. `EditorEngine::snapshot` and `from_snapshot` add the selection and
open a fresh session. Drafts regenerate local IDs and start with empty undo
history. They do not resume a replica. Reject malformed fields, illegal
placements, incorrect arity, noncanonical flags, invalid positions, truncated
input and trailing bytes before replacing an open editor. Save errors must
be explicit. A collaboration checkpoint has the additional P1 obligations.

## P1 — collaboration, Unicode and platform equivalence

For convergence start from the same logical checkpoint and protocol
version. Writer and operation IDs are unique, each ID denotes immutable
content, references resolve in the common history, and causal dependencies
are acyclic. After reconnection, require eventual delivery of the same
finite, dependency-closed update set to each replica. Commit only when all
dependencies are present. Buffer or retry missing dependencies. Delivery
may reorder independent updates and repeat any update. Loss without retry,
conflicting ID reuse and permanently missing dependencies are outside the
convergence hypothesis and still require safe handling.

For [selective deliveries](document_network.rs), a common valid replica
state with patch provenance suffices if all targets are existing patches
and fresh requests are delivered with [causal dependencies](document_causal.rs)
already present. Exact retries may repeat. The same input set gives equal
winning flags, visible IDs and strings for each text node. For the
[initial insertion](first_delivery.rs) each prefix also has a display
prediction from the successful writes, even with rejected requests.
[Successive refreshes](first_chain.rs) connect that prediction to the
authoritative tree, a mapped span and the [writer heads](head_log.rs)
at every prefix when twice the input scalar count fits `usize`.
[Delivery](head_delivery.rs) uses the document index to justify
duplicate handling. The outgoing dependencies contain each observed
writer's maximum recorded ID exactly once, in writer byte order.
This trace admits selective history updates from several writers.
Connecting the receiver's local clock and subsequent commands to the
same trace, including mixed patch delivery, remains open.

Prove no effect on reapplication, causal admission, deterministic conflict
resolution and equivalence of the resulting shared trees for every allowed
order. Include concurrent structural changes, offline edits, local selective
undo and redo, and remapping of local anchors and directional selections.
Local cursors may differ and must each be valid. Loading a checkpoint with
its causal frontier and applying the remaining deltas must be equivalent to
full replay, including future duplicate detection and dependency handling.

For a common logical input sequence and resource profile require

```text
Observe(ExecuteNative(S, O)) = Observe(ExecuteWasm(S, O))
```

Compare each prefix's ordered document and attributes, cursor, directional
selection, edit results, persisted bytes, changes and error semantics. Include
dispatch selections, grouping times and delivery events in the logical
input. Prove UTF-8 byte, Unicode scalar and UTF-16 code-unit conversions
are inverse at valid boundaries, with safe rejection inside encoded scalars.
Prove grapheme boundary behavior in the layers that operate on graphemes,
using an explicit Unicode version. Validate host lengths, input bytes, flags,
indices and ownership before publishing results. For differing machine
limits, parameterize the error by the declared resource profile and require
equivalence at the common limit.

## P2 — CommonMark 0.31.2

Develop the adapter independently of P0. Use the
[CommonMark specification](https://spec.commonmark.org/0.31.2/) to define
a grammar and interpretation over finite Unicode inputs, including
normalization, precedence, references, escaping, delimiter resolution and
opaque HTML. Define the target domain by explicit format and resource rules.
The current parser's depth limit of 128 is a separate implementation
constraint to account for in the domain and rejection proof.

```text
Representable(D) ⇔ ∃ M in domain. CommonMarkSpec(M) ≡md D
ParseImpl(M) ≡md CommonMarkSpec(M)
Representable(D) ⇒ ∃ M. SerializeImpl(D) = Ok(M) ∧ ParseImpl(M) ≡md D
SerializeImpl(D) = Ok(M) ⇒ ParseImpl(M) ≡md D
¬Representable(D) ⇒ SerializeImpl(D) returns an explicit error
```

`≡md` compares the ordered semantic tree, attributes, formatting boundaries
and text. Specify any normalization of adjacent literal runs independently
and justify that it drops no semantic distinction. The current adapter
coalesces adjacent plain text and omits empty plain text leaves. The draft
equivalence keeps even these boundaries. A successful export cannot silently
lose information. The serializer's reparse check needs a separate proof of
the parser and the comparison. Keep partial clipboard formatting distinct
from full document export. Prove shortcut triggers and effects against their
own command rules. An empty heading may be representable. Whether an
individual state is representable never determines document validity.

## Safety and termination at every priority

Use a resource model with integer widths, maximum container sizes, heap and
stack budgets, ID and clock ranges, and host buffer limits. Account for
temporary copies and expansion in addition to the final state. Establish
bounds before indexing, converting, allocating or mutating live state.
Prove progress by a decreasing measure for every loop and recursive path
on finite input. Reject excess safely, without wrapping, invalid Unicode
access, panic, stack exhaustion or a WASM trap. Deep trees are limited by
the resource model, independently of Markdown.

The draft format uses little-endian u32 counts, block ordinals and scalar
offsets, and a u32 UTF-8 byte length strictly below the absence marker
`u32::MAX`. The current draft path caps total nodes at `u32::MAX` for seed
IDs. The decoder decreases the number of unread bytes. A successful
prefix of `n` nodes consumes at least `4 + 5n` bytes, including the root count.
Buffer lengths must fit the target's `isize`. Successful reservation of one
buffer does not establish that all other allocations will succeed.

The shared operation number zero identifies the patch. Its newly numbered
nodes use the one-based traversal index, which must fit in `u32`. Reusing a
shared key consumes no new number. A failed projection must leave the log,
its derived indexes, the clock, history and both ID maps ready for a retry.

Session numbers are process-local and range from zero to `usize::MAX - 1`.
The next value `usize::MAX` means no further session may be allocated.
A Lamport clock may issue `u64::MAX` once. A later request for a positive
number of IDs must fail without advancing the clock. A WASM input buffer
may hold at most `isize::MAX` bytes. Reject requests that exceed this
bound or fail reservation before accepting another host write. A failed
prepare invalidates the previous input until the next successful prepare.

## Proof dependencies and open obligations

The [inventory](README.md) gives the per-function evidence and hypotheses.
For every row below, replace outstanding hypotheses with proofs at reachable
call sites, give witnesses for legal initial states and nontrivial successes,
and cover error branches. Track each new command or block here and in the
production dispatch proof. The final column identifies remaining work.

| Required connection | Evidence so far | Still to discharge |
| --- | --- | --- |
| Constructors → invariant | [Empty forest](../crates/stratalith-document/src/document/tree.rs), [placement](placement.rs), [selection bounds](../crates/stratalith-document/src/document/validation.rs), [empty history and seed clock](history_trace.rs), [empty log and first group](document_seed.rs), [initial text patch](first_insert.rs) | General replica seeding, session allocation, empty-editor policy, owned anchor resolution and all imported states |
| Local IDs → shared keys → initial projection | [Typed ID map](../crates/stratalith-document/src/document/node_map.rs), [inverse lookups](../crates/stratalith-core/src/collaboration/tree/bindings.rs), [arbitrary registration prefixes](binding_trace.rs), [coverage and seeding](../crates/stratalith-core/src/collaboration/tree/binding_projection.rs), [consistent request lists](binding_input.rs) | Derive consistent requests and complete coverage from replica initialization and imported states. Establish provenance of the key for each live node. |
| Log → structural history | [Index maintenance](structural_log.rs), [unique order](scan_order.rs), [production replay](../crates/stratalith-core/src/collaboration/tree/scan.rs), [direct selection of kind and removal mark](kind_choice.rs), [activity from the committed log](log_activity.rs), [initial publication](rebuild_initial.rs) | Establish log append and index invariants across all delivery and recovery paths. Derive matching effects and payload agreement for mixed deliveries. |
| Log → dependencies | [Writer order](../crates/stratalith-core/src/collaboration/tree/writer.rs), [production table](../crates/stratalith-core/src/collaboration/tree/heads.rs), [maximum per writer](head_log.rs), [delivery and exact dependency list](head_delivery.rs), [first local group](first_group.rs) | Maintain the index and table together through general patch delivery, failed publication and recovery. Connect remote clock updates to subsequent local issuance. |
| Structural history → visible keys | [Placement prefixes](replay_layout.rs), [acyclicity](../crates/stratalith-core/src/collaboration/tree/ancestry.rs), [ancestor walk](../crates/stratalith-core/src/collaboration/tree/placement_check.rs), [admission](admitted.rs), [removed text](removed_text.rs), [unique parent-first traversal and caret fallback](README.md#from-placements-to-a-visible-traversal), [determinism](walk_unique.rs) | Establish agreement of the layout and live text across mixed deliveries. Verify the separate public iterator adapter. |
| Visible keys → stable local IDs | [Production allocator](../crates/stratalith-document/src/document/unissued.rs), [binding decision](../crates/stratalith-core/src/collaboration/tree/rebind.rs), [mixed keys and exhaustion](numbering.rs), [historical keys after public batches](rebind_trace.rs), [coverage](visible_after.rs), [agreement with the live tree](visible_install.rs) | Derive allocator position across dependent writes. Carry agreement through replica recovery. |
| Visible sites → structural batch | [Accepted sites](accepted_sites.rs), [recorded kinds and live text](current_text.rs), [first rejection](stream.rs), [success conditions](availability.rs), [production loop](../crates/stratalith-core/src/collaboration/tree/plan.rs), [history through installation](../crates/stratalith-core/src/collaboration/tree/rebuild.rs) | Establish the width bound and supply of fresh IDs across dependent writes at the replica entry point. |
| Structural batch → installed tree | [Diff generation](propose.rs), [retained ancestors](cut_coverage.rs), [survival](diff_live.rs), [exact membership and fields](diff_result.rs), [sibling order](diff_order.rs), [integrated reconstruction](reconstruct.rs), [first paragraph and caret fallback](diff_witness.rs), [first leaf transitions](first_steps.rs) | Derive input widths and show when valid upstream operations always produce an applicable transaction. |
| Scalar ID → visible range | [Run scan](../crates/stratalith-replica/src/text/range_lookup.rs), [index conditions and round trip](anchor_visible.rs), [traversal offsets](replica_queries.rs), [public lookup](../crates/stratalith-replica/src/text/replica.rs), [visible and hidden IDs](first_view.rs) | Preserve the ready replica invariant across all writes and recovery. |
| Block position → node → owned anchor | [Position APIs](resolve_pair.rs), [site selection](resolve_choice.rs), [text blocks](../crates/stratalith-document/src/document/text_block.rs), [projection and reverse lookup of both anchor IDs](anchor_pair.rs), [capture](../crates/stratalith-core/src/collaboration/tree/anchors/capture.rs), [direct resolution](../crates/stratalith-core/src/collaboration/tree/anchors/direct.rs), [session handles](../crates/stratalith-core/src/engine/selection.rs), [selection requests](selection_history.rs) | Establish session uniqueness, callback preconditions, same-revision map coverage and visible text agreement. Derive `located` for directly resolvable targets. Cover inline boundaries, relocation and fallback after changes. |
| Allocation and traversal → valid mutation | [Forest](forest.rs), [order](order.rs), [walk](traversal.rs), [preorder](preorder.rs), [retirement](retirement.rs), [initial assignments](../crates/stratalith-document/src/document/seed_ids.rs), [reservation](reserved_ids.rs), [public projection API](../crates/stratalith-document/src/transaction/projection.rs), [reopening](projection.rs), [allocator and live coverage](assigned_prefix.rs), [assignment history and atomic staging](projection_trace.rs), [fresh ID exhaustion](README.md#node-id-exhaustion), [shared number bounds](../crates/stratalith-core/src/collaboration/tree/builtin.rs) | Resource errors in general commands and replica recovery, provenance of shared keys, all move conditions and preservation of untouched content |
| Replica write → publication | [Actual destination and callback](../crates/stratalith-core/src/collaboration/tree/replica_write.rs), [independent batches](write_trace.rs), [dependent batches](compound_write.rs) | Verify [`write_steps`](../crates/stratalith-core/src/engine/command.rs) and [`Replica::transact`](../crates/stratalith-core/src/collaboration/tree.rs), including log admission, keys, selection capture and failed-step recovery. Keep the direct write last among fallible steps. |
| Mutation → transaction → public command | [Construction and first paragraph](construction.rs), [public dispatch](README.md#public-transaction-api), [mixed sequences from initial targets](README.md#combining-transactions-from-the-initial-tree), [mapping](trace.rs), [mixed stages](mixed.rs), [node insertions, removals and whole-field replacements](structural_batch.rs), [selection mapping](structural_positions.rs), [tracked structural prefixes](structural_run.rs), [initial bounds](initial.rs), [plain text](plain.rs), [selection at each supported prefix](transactions.rs), [mixed typing and replacement prefixes](input_sequence.rs), [quote and list sequences through exhaustion](exhaustion_run.rs) | URL and shortcut effects, iterator laws for other inputs, ordinary command fallback, size and placement premises, changes derived for every variant, editor publication and atomic rejection including failures in platform output |
| Resolved input → local leaf → shared patch | [Direct plan and key lookup](input_patch.rs), [code-block staging and visible IDs](input_route.rs), [registration through proposed code-block edit](binding_input.rs) | Establish the replica index and rendering from the same tree revision, extend the staging comparison to inline blocks, derive operation IDs and dependencies, connect admission to publication and rejection. Prove the [predecessor contract](mark_bounds.rs) for membership, anchored insertion and deletion. |
| Childless block → plain insertion step | [Input plan](first_preview.rs), [public node preview](README.md#previewing-node-edits), [production step](../crates/stratalith-core/src/engine/command/text_step.rs), [tree effect](leaf_effect.rs), [caret and changes](leaf_preview.rs), [observer span](leaf_positions.rs), [step reservation](../crates/stratalith-core/src/engine/issue.rs), [combined preview](leaf_run.rs) | Connect public dispatch, resource checks, shortcut conversion, general inline staging and the final step vector to submission. |
| Staged commands → local history | [Submission](../crates/stratalith-core/src/engine/submission.rs), [step loop](../crates/stratalith-core/src/engine/step_batch.rs), [publication](../crates/stratalith-core/src/engine/publication.rs), [prefix order](publication_order.rs), [second-step rejection](conversion_batch.rs), [conversion Undo and Redo](conversion_cycle.rs) | Derive callback preconditions, capacity and session ownership from the editor. Connect the conversion responses to actual replica and document changes. |
| Initial paragraph → first group | [Patch preparation and admission](first_insert.rs), [saved handles](first_handles.rs), [group replay](first_group.rs), [preview agreement and timing at every local prefix](first_local.rs) | Connect time conversion, [general suffix relocation](../crates/stratalith-core/src/collaboration/tree/anchors.rs), general patch fallback, selection changes, further edits and failure atomicity. |
| Committed command → history → prefixes | [One text write](input_history.rs), [local prefixes](history_trace.rs), [record and replay](history_cycle.rs), [selective replay](undo_replay.rs), [local issuance](document_local.rs), [group and replica replay](document_cycle.rs), [first nonempty cycle](first_replay.rs) | Connect dispatch, timing, patch provenance, tree reconstruction and selection resolution across every mixed trace from `EditorEngine::execute` |
| Ordered tree → bytes → fresh session | [Storage domain](restore_model.rs), [preorder existence](restore_route.rs), [record](snapshot_record.rs), [tree round trip](restore.rs), [directional selection and validation](restore_selection.rs), [ordered ranges](restore_span_order.rs), [snapshot at any tracked structural prefix](structural_checkpoint.rs) | Session handle resolution, resource exhaustion, public error paths, fresh replica initialization and atomic host replacement |
| Delivery and checkpoints → shared tree | [Admission](admission_replay.rs), [undo](undo_saved.rs), [selective delivery prefixes](document_trace.rs), [initial insertion and reversals](first_delivery.rs), [fresh projection](first_refresh.rs), [successive publications and binding restoration](first_chain.rs), [mapped spans](first_map.rs), [local group and saved selections](first_local.rs), [endpoint lookup](first_handles.rs), [position resolution](first_position.rs), [checkpoint on the same tree](first_tracked.rs), [ordered delivery agreement](document_network.rs), [tail extension](chain_display.rs), [capacity](chain_capacity.rs) | Full operation validation, order independence for mixed updates, checkpoint replay, projection and concurrent undo for arbitrary updates |
| Core trace → platform observations | [UTF-16](../crates/stratalith-wasm/src/utf16.rs), [patches](../crates/stratalith-wasm/src/patch.rs), [input slices](../crates/stratalith-wasm/src/input.rs) | All host entry points and integer conversions, grapheme rules, end-to-end compilation and resource behavior |
| Spec → parser → serializer | [Marker rules](../crates/stratalith-markdown/src/parser/blocks/markers.rs), [delimiters](../crates/stratalith-markdown/src/parser/inlines/delimiters.rs), [fences](../crates/stratalith-markdown/src/serialize/fence.rs) | Independent rule formalization, complete parser and serializer, equivalence, representability, explicit rejection and shortcuts |

## Evidence required for completion

Use the shared executable Rust sources via [check.rs](check.rs). Only
contracts, mathematical specifications, proofs and proof harnesses may be
verification-specific. No substitute executable, extra runtime dependency,
`assume`, `admit` or `external_body` may close an obligation. The trust base
currently includes Verus and its standard library contracts, SMT solving,
Rust and WASM compilation, collection and allocator behavior outside the
model, and the host runtime. List remaining trusted assumptions and expose
any unresolved API precondition alongside the affected result.

[CI](../.github/workflows/verify.yml) runs
`verus --no-cheating --crate-type lib verification/check.rs`, native tests,
the default and sync WASM builds, CommonMark checks and a paired native
and WASM collaboration trace. Require passing CI for integration,
including the [feature and browser checks](../.github/workflows/checks.yml).
A repository ruleset must also require the verification check to block a
merge. Completion requires all theorems above connected to public execution
paths, documented contracts and trust boundaries, successful native and WASM
builds, all existing tests and the complete official corpus. Passing examples
and the number of verified functions cannot establish these theorems.
