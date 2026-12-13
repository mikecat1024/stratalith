// Attribute macros on loops and closures are used only in this verification crate.
#![feature(proc_macro_hygiene)]
use id::NodeId;
use vstd::prelude::*;

#[path = "../crates/stratalith-document/src/document/id.rs"]
mod id;
#[path = "../crates/stratalith-document/src/document/node_map.rs"]
mod node_map;
#[path = "../crates/stratalith-document/src/document/store.rs"]
mod store;
#[path = "../crates/stratalith-document/src/document/node.rs"]
mod node;
#[path = "../crates/stratalith-document/src/kind.rs"]
mod kind;
use kind::NodeKind;
#[path = "../crates/stratalith-document/src/document/prune.rs"]
mod prune;
#[path = "../crates/stratalith-document/src/document/relocate.rs"]
mod relocate;
#[path = "../crates/stratalith-document/src/document/suffix.rs"]
mod suffix;
#[path = "../crates/stratalith-document/src/document/join.rs"]
mod join;
#[path = "../crates/stratalith-document/src/document/walk.rs"]
mod walk;
#[path = "../crates/stratalith-document/src/document/cursor.rs"]
mod cursor;
#[path = "../crates/stratalith-document/src/coordinates.rs"]
mod coordinates;
#[path = "../crates/stratalith-markdown/src/parser/inlines/delimiters.rs"]
mod delimiters;
#[path = "../crates/stratalith-markdown/src/serialize/fence.rs"]
mod fence;
#[path = "../crates/stratalith-markdown/src/parser/blocks/markers.rs"]
mod markers;
#[path = "../crates/stratalith-wasm/src/patch.rs"]
mod patch;
#[path = "../crates/stratalith-document/src/remap.rs"]
mod remap;
#[path = "../crates/stratalith-document/src/commit.rs"]
mod commit;
use commit::BlockSpan;
use kind::{HeadingLevel, InlineFormat, ListKind};
type NodeArena = store::Store<node::Node<NodeKind>>;
#[path = "../crates/stratalith-document/src/document/tree.rs"]
mod tree;
#[path = "../crates/stratalith-document/src/document/validation.rs"]
mod validation;
#[path = "../crates/stratalith-document/src/document/placement.rs"]
mod placement;
#[path = "../crates/stratalith-document/src/document/wrap.rs"]
mod wrap;
use tree::Document;
#[path = "../crates/stratalith-document/src/command.rs"]
mod command;
use command::{Edit, ListTarget};
#[path = "../crates/stratalith-document/src/stage.rs"]
mod stage;
#[path = "../crates/stratalith-document/src/document/removals.rs"]
mod removals;
#[path = "../crates/stratalith-document/src/document/offset.rs"]
mod offset;
#[path = "../crates/stratalith-document/src/document/ancestor.rs"]
mod ancestor;
#[path = "../crates/stratalith-document/src/document/text.rs"]
mod text;
#[path = "../crates/stratalith-document/src/document/typing.rs"]
mod typing;
use remap::{Affinity, TextBlockPosition};
#[path = "../crates/stratalith-wasm/src/utf16.rs"]
mod utf16;
mod trace;
mod transactions;
mod exhaustion_run;
#[path = "../crates/stratalith-document/src/transaction/dispatch.rs"]
mod dispatch;
mod construction;
mod plain_targets;
mod public_targets;
mod public_run;
#[path = "../crates/stratalith-document/src/transaction/error.rs"]
mod edit_error;
use edit_error::EditError;
#[path = "../crates/stratalith-document/src/document/handler.rs"]
mod handler;
use validation::PositionError;
use placement::DocumentError;
use tree::empty;
#[path = "../crates/stratalith-document/src/transaction/mapping.rs"]
mod mapping;
mod mixed;
mod replacement;
mod plain;
mod initial;
mod traversal;

verus! {
// Exercise the actual functions compositionally for arbitrary block lengths.
fn round_trips(p: usize, size: usize, at: usize, len: usize, downstream: bool)
    requires p <= size, at <= size, size + len <= usize::MAX,
{
    let after = coordinates::insert(p, at, len, downstream);
    assert(after <= size + len);
    let restored = coordinates::delete(after, at, at + len);
    assert(restored == p);

    let (right, offset) = coordinates::split(p, at, downstream);
    if right {
        assert(offset <= size - at);
        let joined = coordinates::join(offset, at);
        assert(joined == p);
    } else {
        assert(offset <= at && offset == p);
    }
}
}

#[path = "../crates/stratalith-markdown/src/parser/normalize.rs"]
mod normalize;

verus! {
// For any scalar boundary, the production editor offset and the WASM
// conversion agree on the exact number of UTF-16 code units.
fn unicode_round_trip(text: &str, n: usize) -> (r: usize)
    requires n <= text@.len(), 2 * vstd::utf8::encode_utf8(text@).len() <= usize::MAX,
    ensures r == utf16::utf16_len(text@.take(n as int)),
{
    let end = coordinates::byte_offset(text, n);
    let bytes = text.as_bytes();
    proof {
        vstd::utf8::encode_utf8_valid_utf8(text@);
        if end < bytes.len() {
            vstd::utf8::is_char_boundary_iff_not_is_continuation_byte(bytes@, end as int);
        }
        utf16::prefix_count(text@, n as int);
    }
    utf16::round_trip(bytes, end)
}
}

#[path = "../crates/stratalith-markdown/src/parser/blocks/columns.rs"]
mod columns;

#[path = "../crates/stratalith-codec/src/reader.rs"]
mod reader;
#[path = "../crates/stratalith-history/src/boundary.rs"]
mod boundary;

verus! {
fn undo_redo_boundary(applied: usize, len: usize)
    requires 0 < applied <= len,
{
    let (index, next) = boundary::HistoryCommand::Undo.target(applied, len).unwrap();
    let (redo, restored) = boundary::HistoryCommand::Redo.target(next, len).unwrap();
    assert(redo == index && restored == applied);
}
}

verus! {
// Restoration survives a failed allocation and never overwrites a fresh node.
fn restore_after_allocation<T>(arena: &mut store::Store<node::Node<T>>, retired: NodeId, value: T)
    -> (fresh: Option<NodeId>)
    requires
        old(arena).indexed(), old(arena).nodes@.contains_key(retired.0),
    ensures
        final(arena).indexed(), fresh.is_some() == (old(arena).next_id < u64::MAX),
        match fresh {
            Some(id) => {
                &&& id != retired && id.0 == old(arena).next_id
                &&& final(arena).next_id == old(arena).next_id + 1
                &&& final(arena).nodes@ == old(arena).nodes@.insert(id.0, final(arena).nodes@[id.0])
                &&& final(arena).nodes@[id.0].kind == value
            },
            None => final(arena).nodes@ == old(arena).nodes@ && final(arena).next_id == old(arena).next_id,
        },
{
    let saved = arena.remove(retired).unwrap();
    let fresh = arena.allocate_node(None, value);
    let missing = arena.get(retired);
    assert(missing.is_none());
    let restored = arena.register_node(saved);
    assert(restored);
    proof {
        if let Some(id) = fresh {
            assert(arena.nodes@ =~= old(arena).nodes@.insert(id.0, arena.nodes@[id.0]));
        } else {
            assert(arena.nodes@ =~= old(arena).nodes@);
        }
    }
    fresh
}
}
mod forest;
mod cut_width;
#[path = "placement.rs"]
mod placement_invariant;
mod wrapping;
mod order;

#[path = "../crates/stratalith-core/src/engine/command/replacement.rs"]
mod command_replacement;
#[path = "../crates/stratalith-core/src/engine/command/endpoints.rs"]
mod command_endpoints;
#[path = "../crates/stratalith-core/src/engine/command/input.rs"]
mod command_input;
mod replacement_frame;
mod input_history;
mod input_patch;
mod input_route;
mod input_sequence;
#[path = "../crates/stratalith-core/src/engine/command/shortcuts/trigger.rs"]
mod shortcut_trigger;
#[path = "../crates/stratalith-core/src/engine/caret.rs"]
mod caret;
#[path = "../crates/stratalith-replica/src/text/splice.rs"]
mod splice;
use splice::TextSplice;
#[path = "../crates/stratalith-core/src/collaboration/tree/splice_patch.rs"]
mod splice_patch;
#[path = "../crates/stratalith-replica/src/text/visible.rs"]
mod visible;
#[path = "../crates/stratalith-replica/src/text/range_lookup.rs"]
mod range_lookup;
#[path = "../crates/stratalith-replica/src/text/visibility.rs"]
mod visibility;
#[path = "../crates/stratalith-crdt/src/lww_register.rs"]
mod lww_register;
#[path = "../crates/stratalith-replica/src/undo.rs"]
mod undo;
mod visible_index;
#[path = "../crates/stratalith-replica/src/text/element.rs"]
mod element;
mod operation_order;
mod undo_order;
mod undo_update;
mod undo_history;
mod undo_agreement;
#[path = "../crates/stratalith-history/src/operation_log.rs"]
mod operation_log;
mod undo_log;
#[path = "../crates/stratalith-replica/src/text/state.rs"]
mod state;
mod undo_live;
mod undo_output;
mod undo_forecast;
mod undo_replay;
#[path = "../crates/stratalith-replica/src/text/past_text.rs"]
mod past_text;
mod undo_snapshot;
mod undo_saved;
#[path = "../crates/stratalith-replica/src/text/historical.rs"]
mod historical;
#[path = "../crates/stratalith-replica/src/text/membership.rs"]
mod membership;
mod undo_render;
mod element_order;
#[path = "../crates/stratalith-replica/src/text/run.rs"]
mod run;
mod run_map;
mod registration;
#[path = "../crates/stratalith-replica/src/text/attach.rs"]
mod attach;
mod attachment;
mod attachment_order;
mod attachment_parent;
mod attachment_rank;
mod attachment_values;
mod attachment_history;
mod replica_frontier;
mod replica_offsets;
mod replica_walk;
#[path = "../crates/stratalith-replica/src/text/reindex.rs"]
mod reindex;
mod replica_lookup;
mod replica_capacity;
mod replica_queries;
mod first_success;
mod registration_history;
#[path = "../crates/stratalith-replica/src/text/sibling.rs"]
mod sibling;
mod sibling_order;

#[path = "../crates/stratalith-history/src/record_index.rs"]
mod record_index;

#[path = "../crates/stratalith-replica/src/text/cut.rs"]
mod cut;
mod mark_bounds;
mod mark_frame;
#[path = "../crates/stratalith-replica/src/text/deletion.rs"]
mod deletion;
mod mark_effect;
mod replica_population;
mod mark_query;
mod scalar_order;
mod scalar_index;
mod scalar_filter;
mod split_order;
mod scalar_text;
mod mark_path;
mod mark_order;
mod scalar_render;
mod head_query;
mod tail_record;
mod tail_walk;
mod tail_chain;
mod chain_capacity;
mod chain_display;
mod tail_render;
mod tail_rows;
mod tail_index;
#[path = "../crates/stratalith-replica/src/text/tail.rs"]
mod tail;
mod tail_site;
mod tail_history;
mod tail_request;
mod tail_query;
#[path = "../crates/stratalith-replica/src/text/admission.rs"]
mod admission;
mod admission_lookup;
mod admission_check;
mod admission_spans;
mod admission_record;
mod admission_log;
mod admission_prepared;
mod admission_tail;
mod admission_plan;
mod admission_replay;

#[path = "../crates/stratalith-core/src/engine/snapshot_header.rs"]
mod snapshot_header;
mod snapshot_header_roundtrip;
#[path = "../crates/stratalith-document/src/binary/shape.rs"]
mod snapshot_shape;
#[path = "../crates/stratalith-codec/src/field.rs"]
mod field;
mod snapshot_field;
use field::Writer;
use reader::Reader;
#[path = "../crates/stratalith-document/src/binary/layout.rs"]
mod layout;
#[path = "../crates/stratalith-document/src/binary/emit.rs"]
mod emit;
#[path = "../crates/stratalith-document/src/binary/payload.rs"]
mod payload;
mod payload_injective;
mod snapshot_record;
mod restore_model;
mod restore_advance;
mod restore_placement;
mod restore_equiv;
mod restore;
mod restore_walk;
mod restore_order;
mod restore_witness;
mod restore_save;
#[path = "../crates/stratalith-document/src/document/persist.rs"]
mod persist;

mod restore_frontier;
mod restore_cover;
mod restore_route;
mod restore_rank;
mod restore_lookup;
#[path = "../crates/stratalith-document/src/document/ordinal.rs"]
mod ordinal;
mod restore_reindex;
use ordinal::{block_at_ordinal, block_ordinal};
mod restore_width;
mod restore_selection;

mod resolve_path;
mod resolve_choice;
mod resolve_lookup;
mod resolve_scan;
#[path = "../crates/stratalith-document/src/document/resolve.rs"]
mod resolve;
#[path = "../crates/stratalith-document/src/document/text_block.rs"]
mod text_block;
use resolve::NodePosition;
mod restore_sites;
mod resolve_correspond;
mod resolve_kind;
mod anchor_visible;
#[path = "../crates/stratalith-core/src/collaboration/tree/anchors/side.rs"]
mod anchor_side;
mod resolve_pair;
mod anchor_pair;

#[path = "../crates/stratalith-history/src/undo.rs"]
mod local_history;
use local_history::UndoHistory;
mod preorder;
mod span_order;
#[path = "../crates/stratalith-document/src/document/selection.rs"]
mod selection;
use element::{ElementId, OperationId};
use anchor_side as side;
#[path = "../crates/stratalith-core/src/collaboration/tree/anchors/endpoint.rs"]
mod endpoint;
#[path = "../crates/stratalith-core/src/collaboration/tree/anchors/capture.rs"]
mod anchor_capture;
#[path = "../crates/stratalith-core/src/collaboration/tree/anchors/direct.rs"]
mod anchor_direct;
mod collaboration {
    pub(crate) use crate::element::ElementSpan;
    pub(crate) mod tree {
        pub(crate) use crate::endpoint::{Anchor, Endpoint, SessionId};
    }
}
mod local_groups;
#[path = "../crates/stratalith-core/src/engine/selection.rs"]
mod session_selection;
mod restore_span_order;
mod selection_history;
use session_selection::Selection;
#[path = "../crates/stratalith-core/src/engine/edit_group.rs"]
mod edit_group;
#[path = "../crates/stratalith-crdt/src/lamport_clock.rs"]
mod lamport_clock;
use boundary::HistoryCommand;
use lamport_clock::LamportClock;
use edit_group::EditGroup;
#[path = "../crates/stratalith-core/src/engine/replay.rs"]
mod replay;
#[path = "../crates/stratalith-core/src/engine/issue.rs"]
mod issue;
mod history_cycle;
mod history_ids;
mod history_trace;
#[path = "../crates/stratalith-core/src/engine/publication.rs"]
mod publication;
mod publication_order;
#[path = "../crates/stratalith-core/src/engine/submission.rs"]
mod submission;
#[path = "../crates/stratalith-core/src/engine/step_batch.rs"]
mod step_batch;
mod conversion_batch;
mod conversion_cycle;
#[path = "../crates/stratalith-wasm/src/input.rs"]
mod input;

use admission::ApplyError;
use element::TextEdit;
use operation_log::OperationLog;
type UndoState = undo_update::Groups;
#[path = "../crates/stratalith-core/src/collaboration/tree/operation.rs"]
mod document_operation;
use document_operation::{DocumentEdit, DocumentOperation, NodeEdit};
#[path = "../crates/stratalith-core/src/collaboration/tree/dependencies.rs"]
mod dependencies;
#[path = "../crates/stratalith-core/src/collaboration/tree/membership.rs"]
mod document_membership;
#[path = "../crates/stratalith-core/src/collaboration/tree/targets.rs"]
mod targets;
use element::TextOperation;
use operation_log::{ApplyOutcome, RecordError};
mod document_log;
#[path = "../crates/stratalith-replica/src/text/replica.rs"]
mod text_replica;
use text_replica::TextReplica;
#[path = "../crates/stratalith-core/src/collaboration/tree/propagate.rs"]
mod propagate;
mod document_winners;
#[path = "../crates/stratalith-core/src/collaboration/tree/selective.rs"]
mod selective;
mod document_effects;
mod document_flags;
mod document_trace;
mod document_seed;
mod document_local;
mod document_render;
mod document_cycle;

mod first_run;
mod first_patch;
mod first_history;
mod first_cycle;
#[path = "../crates/stratalith-replica/src/text/first.rs"]
mod first;
#[path = "../crates/stratalith-core/src/collaboration/tree/patch_text.rs"]
mod patch_text;
mod first_publish;
#[path = "../crates/stratalith-replica/src/text/validation.rs"]
mod text_validation;
#[path = "../crates/stratalith-core/src/collaboration/tree/builtin.rs"]
mod builtin;
mod replay_layout;
#[path = "../crates/stratalith-document/src/document/cuts.rs"]
mod cuts;
#[path = "../crates/stratalith-document/src/document/sibling_positions.rs"]
mod sibling_positions;
#[path = "../crates/stratalith-core/src/collaboration/tree/sibling_counts.rs"]
mod sibling_counts;
#[path = "../crates/stratalith-core/src/collaboration/tree/diff.rs"]
mod diff;
mod diff_budget;
mod kind_comparison;
mod propose;
#[path = "../crates/stratalith-core/src/collaboration/tree/materialize.rs"]
mod materialize;
mod catalog;
mod kind_choice;
mod scan_order;
mod structural_log;
#[path = "../crates/stratalith-core/src/collaboration/tree/recorded_kind.rs"]
mod recorded_kind;
#[path = "../crates/stratalith-core/src/collaboration/tree/tombstones.rs"]
mod tombstones;
#[path = "../crates/stratalith-core/src/collaboration/tree/text_reads.rs"]
mod text_reads;
mod current_text;
mod removed_text;
mod log_activity;
mod stream;
mod availability;
#[path = "../crates/stratalith-core/src/collaboration/tree/plan.rs"]
mod plan;
#[path = "../crates/stratalith-core/src/collaboration/tree/rebuild.rs"]
mod rebuild;
mod diff_members;
mod diff_live;
mod diff_result;
mod diff_priority;
mod diff_order;
mod diff_indices;
mod diff_insert;
mod reconstruct;
mod diff_witness;
mod rebuild_initial;
mod cut_coverage;
use builtin::{ROOT_PARAGRAPH, FIRST_TEXT, CARET_PARAGRAPH};
#[path = "../crates/stratalith-core/src/collaboration/tree/patch_check.rs"]
mod patch_check;
mod first_replay;
#[path = "../crates/stratalith-core/src/collaboration/tree/patch.rs"]
mod document_patch;
mod first_view;
mod first_insert;
mod first_index;
mod first_projection;
mod first_applied;
mod first_diff;
mod first_cut;
mod first_steps;
mod first_chain;
mod first_local_log;
#[path = "../crates/stratalith-core/src/collaboration/tree/writer.rs"]
mod writer;
#[path = "../crates/stratalith-core/src/collaboration/tree/heads.rs"]
mod heads;
mod head_log;
mod head_delivery;
#[path = "../crates/stratalith-core/src/engine/command/empty_text.rs"]
mod empty_text;
mod leaf_effect;
mod leaf_positions;
mod leaf_preview;
mod first_preview;
#[path = "../crates/stratalith-core/src/collaboration/tree/initial_patch.rs"]
mod initial_patch;
mod leaf_run;
#[path = "../crates/stratalith-core/src/engine/command/text_step.rs"]
mod text_step;
mod first_group;
mod first_handles;
mod first_local;
mod first_position;
mod first_map;
mod first_saved;
mod first_tracked;
mod first_refresh;
mod document_convergence;
mod document_delivery;
mod first_delivery;
mod document_causal;
mod document_network;
#[path = "../crates/stratalith-document/src/document/identity.rs"]
mod identity;
#[path = "../crates/stratalith-document/src/document/registry.rs"]
mod registry;
mod retirement;
#[path = "../crates/stratalith-document/src/document/reservations.rs"]
mod reservations;
mod reserved_ids;
#[path = "../crates/stratalith-document/src/document/seed_ids.rs"]
mod seed_ids;
#[path = "../crates/stratalith-document/src/document/project.rs"]
mod project;
mod projection;
mod structural_width;
mod assigned_prefix;
#[path = "../crates/stratalith-document/src/document/mutation.rs"]
mod mutation;
mod structural_batch;
#[path = "../crates/stratalith-document/src/transaction/projection.rs"]
mod projected;
use projected::ProjectedDocument;
#[path = "../crates/stratalith-core/src/collaboration/tree/bindings.rs"]
mod bindings;
use bindings::NodeMap;
#[path = "../crates/stratalith-core/src/collaboration/tree/binding_projection.rs"]
mod binding_projection;
#[path = "../crates/stratalith-core/src/collaboration/tree/replica_write.rs"]
mod replica_write;
mod write_trace;
mod compound_write;
mod visible_after;
mod visible_install;
mod binding_trace;
mod binding_input;
#[path = "../crates/stratalith-core/src/collaboration/tree/rebind.rs"]
mod rebind;
mod rebind_trace;
#[path = "../crates/stratalith-document/src/document/unissued.rs"]
mod unissued;
mod numbering;
mod projection_trace;
mod structural_example;
mod node_delta;
mod node_capture;
mod deferred_log;
mod pruned_log;
mod destination;
mod structural_positions;
mod structural_run;
mod structural_storage;
mod structural_header;
