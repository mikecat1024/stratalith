#![cfg(feature = "sync")]

use std::io::Write;
use std::process::{Command as Process, Stdio};
use stratalith_core::builder::{document, paragraph, text, text_block};
use stratalith_core::collaboration::{ApplyOutcome, DocumentOperation};
use stratalith_core::{
    Affinity, BlockSpan, Command, EditorEngine, HeadingLevel, TextBlockPosition, kind,
};

fn editor(writer: u8) -> EditorEngine {
    let doc = document([paragraph([])]).unwrap();
    let at = TextBlockPosition {
        block: doc.blocks()[0],
        offset: 0,
        affinity: Affinity::Downstream,
    };
    let mut editor = EditorEngine::new(doc, BlockSpan::caret(at)).unwrap();
    editor.start_sharing([writer; 16]).unwrap();
    editor
}

fn field(trace: &mut Vec<u8>, bytes: &[u8]) {
    trace.extend(u32::try_from(bytes.len()).unwrap().to_le_bytes());
    trace.extend(bytes);
}

// Each prefix includes the entire operation log so a rejected update cannot
// silently append a record or advance the log interval returned by a command.
fn observe(trace: &mut Vec<u8>, editor: &EditorEngine, outcome: &str) {
    field(trace, outcome.as_bytes());
    field(trace, &editor.snapshot().unwrap());
    trace.extend(u32::try_from(editor.operations().len()).unwrap().to_le_bytes());
    for op in editor.operations() {
        field(trace, &op.to_bytes());
    }
}

fn local(
    trace: &mut Vec<u8>,
    editor: &mut EditorEngine,
    writer: u8,
    command: Command,
) -> DocumentOperation {
    let (opcode, input) = match &command {
        Command::InsertText(value) => (0, value.as_str()),
        Command::Undo => (4, ""),
        Command::Redo => (5, ""),
        Command::Paste { .. } => (10, "# Title"),
        _ => unreachable!(),
    };
    trace.extend([writer, opcode]);
    field(trace, input.as_bytes());
    let committed = editor.execute(command, editor.selection(), None).unwrap();
    let [op] = committed else { panic!("expected a single update") };
    let op = op.clone();
    observe(trace, editor, "applied");
    op
}

fn deliver(trace: &mut Vec<u8>, editor: &mut EditorEngine, writer: u8, op: &DocumentOperation) {
    trace.extend([writer, 255]);
    field(trace, &op.to_bytes());
    let before = editor.snapshot().unwrap();
    let count = editor.operations().len();
    let outcome = match editor.apply_remote(op) {
        Ok(ApplyOutcome::Applied) => "applied".to_owned(),
        Ok(ApplyOutcome::Duplicate) => "duplicate".to_owned(),
        Err(error) => error.to_string(),
    };
    if outcome != "applied" {
        assert_eq!(editor.snapshot().unwrap(), before);
        assert_eq!(editor.operations().len(), count);
    }
    observe(trace, editor, &outcome);
}

#[test]
#[ignore = "requires the sync-enabled wasm-release build and Node.js"]
fn hidden_leaf_delivery() {
    let mut trace = Vec::new();
    let (mut alice, mut bob) = (editor(1), editor(2));
    let insert = local(&mut trace, &mut alice, 1, Command::InsertText("猫🌱".into()));
    let root = alice.document().blocks()[0];
    let original = alice.document().node(root).unwrap().children()[0];
    let undo = local(&mut trace, &mut alice, 1, Command::Undo);
    let target = bob.selection();
    let heading = kind::Heading { level: HeadingLevel::H1 };
    let fragment = document([text_block(heading, [text("Title")])]).unwrap();
    let paste = local(&mut trace, &mut bob, 2, Command::Paste { target, fragment });

    // Undo arrives too early. Retry it after its dependency while the root
    // paragraph is hidden, then return to that paragraph and type.
    deliver(&mut trace, &mut bob, 2, &undo);
    assert_eq!(bob.operations().len(), 1);
    for op in [&insert, &insert, &undo, &undo] {
        deliver(&mut trace, &mut bob, 2, op);
    }
    let reveal = local(&mut trace, &mut bob, 2, Command::Undo);
    let other = local(&mut trace, &mut bob, 2, Command::InsertText("犬".into()));
    for op in [&paste, &reveal, &other, &other] {
        deliver(&mut trace, &mut alice, 1, op);
    }
    assert!(alice.document().node(original).is_none());
    let redo = local(&mut trace, &mut alice, 1, Command::Redo);
    deliver(&mut trace, &mut bob, 2, &redo);
    deliver(&mut trace, &mut bob, 2, &redo);
    assert_eq!(alice.document().node(root).unwrap().children().len(), 2);
    assert_eq!(&alice.snapshot().unwrap()[20..], &bob.snapshot().unwrap()[20..]);

    let mut child = Process::new("node")
        .current_dir(concat!(env!("CARGO_MANIFEST_DIR"), "/../.."))
        .args(["--wasm-max-mem-pages=256", "verification/wasm_projection.mjs"])
        .stdin(Stdio::piped())
        .spawn()
        .unwrap();
    child.stdin.take().unwrap().write_all(&trace).unwrap();
    assert!(child.wait().unwrap().success());
}
