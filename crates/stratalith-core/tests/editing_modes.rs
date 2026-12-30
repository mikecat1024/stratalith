#![cfg(feature = "collaboration")]

use stratalith_core::{
    Affinity, BlockSpan, Command, EditorEngine, TextBlockPosition, builder, collaboration,
};

#[test]
fn local_commands_and_shared_replay_agree_through_undo_and_redo() {
    let open = || {
        let document = builder::document([builder::paragraph([])]).unwrap();
        let caret = BlockSpan::caret(TextBlockPosition {
            block: document.blocks()[0],
            offset: 0,
            affinity: Affinity::Downstream,
        });
        EditorEngine::new(document, caret).unwrap()
    };
    let mut local = open();
    let target = deltalith_protocol::TargetId([1; 16]);
    let mut author = collaboration::share(open(), target, [2; 16]).unwrap();
    let mut reader = collaboration::share(open(), target, [3; 16]).unwrap();

    type Step = (fn() -> Command, &'static [&'static str]);
    let steps: [Step; 5] = [
        (|| Command::InsertText("旅".into()), &["旅"]),
        (|| Command::Enter, &["旅", ""]),
        (|| Command::InsertText("next".into()), &["旅", "next"]),
        (|| Command::Undo, &["旅", ""]),
        (|| Command::Redo, &["旅", "next"]),
    ];
    for (command, expected) in steps {
        let local_selection = local.selection();
        let shared_selection = author.replica.selection();

        local.execute(command(), local_selection, None).unwrap();
        let updates =
            collaboration::execute(&mut author, command(), shared_selection, None).unwrap();
        assert!(!updates.outgoing.is_empty());
        for delta in updates.outgoing {
            let report = reader.receive(delta).unwrap();

            assert_eq!(report.applied, 1);
            assert!(report.rejected.is_empty());
        }
        assert_eq!(reader.replica.operations(), author.replica.operations());

        for document in [
            local.document(),
            author.replica.document(),
            reader.replica.document(),
        ] {
            let text: Vec<_> = document
                .blocks()
                .iter()
                .map(|&block| document.text_content(block).unwrap())
                .collect();
            assert_eq!(text, expected);
        }
    }
}
