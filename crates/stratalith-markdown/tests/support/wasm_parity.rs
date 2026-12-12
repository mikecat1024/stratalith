use std::io::Write;
use std::process::{Command, Stdio};
use stratalith_markdown::{parse, serialize};

#[path = "../../../stratalith-wasm/src/tree.rs"]
mod tree;

pub(super) fn compare(examples: &[&str]) {
    let mut child = Command::new("node")
        .current_dir(concat!(env!("CARGO_MANIFEST_DIR"), "/../.."))
        .args(["verification/wasm.mjs", "--commonmark"])
        .stdin(Stdio::piped())
        .spawn()
        .unwrap();
    let mut input = child.stdin.take().unwrap();
    for &source in examples {
        let document = parse(source).unwrap();
        let bytes = tree::encode(&document);
        let canonical = serialize(&document).unwrap();
        assert_eq!(
            serialize(&tree::decode(&bytes).unwrap()).unwrap(),
            canonical
        );
        for field in [source.as_bytes(), &bytes, canonical.as_bytes()] {
            input
                .write_all(&(field.len() as u32).to_le_bytes())
                .unwrap();
            input.write_all(field).unwrap();
        }
    }
    drop(input);
    assert!(child.wait().unwrap().success());
}
