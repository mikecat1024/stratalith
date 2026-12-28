use super::*;

#[stratalith_macros::stratest]
#[case::backspace_converts_empty_nested_ordered_item_to_paragraph_in_parent_item(
    // ```markdown
    // 1. Hello
    //    1. $$
    // ```
    Scenario::new(
        [
            block(
                BlockKind::List(kind::List{
                    kind: ListKind::Ordered { start: 1 },
                    tight: true,
                }),
                [
                    block(
                        BlockKind::ListItem(kind::ListItem),
                        [
                            paragraph([text("Hello")]),
                            block(
                                BlockKind::List(kind::List{
                                    kind: ListKind::Ordered { start: 1 },
                                    tight: true,
                                }),
                                [block(BlockKind::ListItem(kind::ListItem), [paragraph([])])],
                            ),
                        ],
                    )
                ],
            )
        ]
    ),
    [
        (
            Command::Backspace,
            // ```markdown
            // 1. Hello
            //
            //    $$
            // ```
            Scenario::new(
                [
                    block(
                        BlockKind::List(kind::List{
                            kind: ListKind::Ordered { start: 1 },
                            tight: true,
                        }),
                        [
                            block(
                                BlockKind::ListItem(kind::ListItem),
                                [paragraph([text("Hello")]), paragraph([])],
                            )
                        ],
                    ),
                ]
            ),
        )
    ],
)]
// Notion block shortcuts
#[case::indent_bullet_item_moves_under_previous_item(
    // ```markdown
    // - parent
    // - ch$$ild
    // ```
    Scenario::new([block(
        BlockKind::List(kind::List{
            kind: ListKind::Bullet,
            tight: true,
        }),
        [
            block(BlockKind::ListItem(kind::ListItem), [paragraph([text("parent")])]),
            block(BlockKind::ListItem(kind::ListItem), [paragraph([text("child")])]),
        ],
    )])
    .at(&[0, 1, 0], 2),
    [(
        Command::IndentListItem,
        // ```markdown
        // - parent
        //   - ch$$ild
        // ```
        Scenario::new([block(
            BlockKind::List(kind::List{
                kind: ListKind::Bullet,
                tight: true,
            }),
            [block(
                BlockKind::ListItem(kind::ListItem),
                [
                    paragraph([text("parent")]),
                    block(
                        BlockKind::List(kind::List{
                            kind: ListKind::Bullet,
                            tight: true,
                        }),
                        [block(BlockKind::ListItem(kind::ListItem), [paragraph([text("child")])])],
                    ),
                ],
            )],
        )])
        .at(&[0, 0, 1, 0, 0], 2),
    )],
)]
#[case::indent_bullet_item_keeps_child_and_following_sibling_at_their_depths(
    // ```markdown
    // - before
    // - ta$$rget
    //   - child
    // - after
    // ```
    Scenario::new([block(
        BlockKind::List(kind::List{
            kind: ListKind::Bullet,
            tight: true,
        }),
        [
            block(BlockKind::ListItem(kind::ListItem), [paragraph([text("before")])]),
            block(
                BlockKind::ListItem(kind::ListItem),
                [
                    paragraph([text("target")]),
                    block(
                        BlockKind::List(kind::List{
                            kind: ListKind::Bullet,
                            tight: true,
                        }),
                        [block(BlockKind::ListItem(kind::ListItem), [paragraph([text("child")])])],
                    ),
                ],
            ),
            block(BlockKind::ListItem(kind::ListItem), [paragraph([text("after")])]),
        ],
    )])
    .at(&[0, 1, 0], 2),
    [(
        Command::IndentListItem,
        // ```markdown
        // - before
        //   - ta$$rget
        //   - child
        // - after
        // ```
        Scenario::new([block(
            BlockKind::List(kind::List{
                kind: ListKind::Bullet,
                tight: true,
            }),
            [
                block(
                    BlockKind::ListItem(kind::ListItem),
                    [
                        paragraph([text("before")]),
                        block(
                            BlockKind::List(kind::List{
                                kind: ListKind::Bullet,
                                tight: true,
                            }),
                            [
                                block(BlockKind::ListItem(kind::ListItem), [paragraph([text("target")])]),
                                block(BlockKind::ListItem(kind::ListItem), [paragraph([text("child")])]),
                            ],
                        ),
                    ],
                ),
                block(BlockKind::ListItem(kind::ListItem), [paragraph([text("after")])]),
            ],
        )])
        .at(&[0, 0, 1, 0, 0], 2),
    )],
)]
#[case::indent_middle_bullet_leaves_following_sibling_at_top_level(
    // ```markdown
    // - before
    // - ta$$rget
    // - after
    // ```
    Scenario::new([block(
        BlockKind::List(kind::List{
            kind: ListKind::Bullet,
            tight: true,
        }),
        [
            block(BlockKind::ListItem(kind::ListItem), [paragraph([text("before")])]),
            block(BlockKind::ListItem(kind::ListItem), [paragraph([text("target")])]),
            block(BlockKind::ListItem(kind::ListItem), [paragraph([text("after")])]),
        ],
    )])
    .at(&[0, 1, 0], 2),
    [(
        Command::IndentListItem,
        // ```markdown
        // - before
        //   - ta$$rget
        // - after
        // ```
        Scenario::new([block(
            BlockKind::List(kind::List{
                kind: ListKind::Bullet,
                tight: true,
            }),
            [
                block(
                    BlockKind::ListItem(kind::ListItem),
                    [
                        paragraph([text("before")]),
                        block(
                            BlockKind::List(kind::List{
                                kind: ListKind::Bullet,
                                tight: true,
                            }),
                            [block(BlockKind::ListItem(kind::ListItem), [paragraph([text("target")])])],
                        ),
                    ],
                ),
                block(BlockKind::ListItem(kind::ListItem), [paragraph([text("after")])]),
            ],
        )])
        .at(&[0, 0, 1, 0, 0], 2),
    )],
)]
#[case::indent_first_nested_bullet_keeps_its_depth(
    // ```markdown
    // - before
    //   - ta$$rget
    // - after
    // ```
    Scenario::new([block(
        BlockKind::List(kind::List{
            kind: ListKind::Bullet,
            tight: true,
        }),
        [
            block(
                BlockKind::ListItem(kind::ListItem),
                [
                    paragraph([text("before")]),
                    block(
                        BlockKind::List(kind::List{
                            kind: ListKind::Bullet,
                            tight: true,
                        }),
                        [block(BlockKind::ListItem(kind::ListItem), [paragraph([text("target")])])],
                    ),
                ],
            ),
            block(BlockKind::ListItem(kind::ListItem), [paragraph([text("after")])]),
        ],
    )])
    .at(&[0, 0, 1, 0, 0], 2),
    [(
        Command::IndentListItem,
        // ```markdown
        // - before
        //   - ta$$rget
        // - after
        // ```
        Scenario::new([block(
            BlockKind::List(kind::List{
                kind: ListKind::Bullet,
                tight: true,
            }),
            [
                block(
                    BlockKind::ListItem(kind::ListItem),
                    [
                        paragraph([text("before")]),
                        block(
                            BlockKind::List(kind::List{
                                kind: ListKind::Bullet,
                                tight: true,
                            }),
                            [block(BlockKind::ListItem(kind::ListItem), [paragraph([text("target")])])],
                        ),
                    ],
                ),
                block(BlockKind::ListItem(kind::ListItem), [paragraph([text("after")])]),
            ],
        )])
        .at(&[0, 0, 1, 0, 0], 2),
    )],
)]
#[case::outdent_first_nested_bullet_keeps_following_bullet_at_its_depth(
    // ```markdown
    // - before
    //   - ta$$rget
    //   - after
    // ```
    Scenario::new([block(
        BlockKind::List(kind::List{
            kind: ListKind::Bullet,
            tight: true,
        }),
        [block(
        BlockKind::ListItem(kind::ListItem),
        [
            paragraph([text("before")]),
            block(
                BlockKind::List(kind::List{
                    kind: ListKind::Bullet,
                    tight: true,
                }),
                [
                    block(BlockKind::ListItem(kind::ListItem), [paragraph([text("target")])]),
                    block(BlockKind::ListItem(kind::ListItem), [paragraph([text("after")])]),
                ],
            ),
        ],
    )],
    )])
    .at(&[0, 0, 1, 0, 0], 2),
    [(
        Command::OutdentListItem,
        // ```markdown
        // - before
        // - ta$$rget
        //   - after
        // ```
        Scenario::new([block(
            BlockKind::List(kind::List{
                kind: ListKind::Bullet,
                tight: true,
            }),
            [
                block(BlockKind::ListItem(kind::ListItem), [paragraph([text("before")])]),
                block(
                    BlockKind::ListItem(kind::ListItem),
                    [
                        paragraph([text("target")]),
                        block(
                            BlockKind::List(kind::List{
                                kind: ListKind::Bullet,
                                tight: true,
                            }),
                            [block(BlockKind::ListItem(kind::ListItem), [paragraph([text("after")])])],
                        ),
                    ],
                ),
            ],
        )])
        .at(&[0, 1, 0], 2),
    )],
)]
#[case::outdent_numbered_item_promotes_one_level(
    // ```markdown
    // 1. parent
    //    1. ch$$ild
    // ```
    Scenario::new([block(
        BlockKind::List(kind::List{
            kind: ListKind::Ordered { start: 1 },
            tight: true,
        }),
        [block(
            BlockKind::ListItem(kind::ListItem),
            [
                paragraph([text("parent")]),
                block(
                    BlockKind::List(kind::List{
                        kind: ListKind::Ordered { start: 1 },
                        tight: true,
                    }),
                    [block(BlockKind::ListItem(kind::ListItem), [paragraph([text("child")])])],
                ),
            ],
        )],
    )])
    .at(&[0, 0, 1, 0, 0], 2),
    [(
        Command::OutdentListItem,
        // ```markdown
        // 1. parent
        // 2. ch$$ild
        // ```
        Scenario::new([block(
            BlockKind::List(kind::List{
                kind: ListKind::Ordered { start: 1 },
                tight: true,
            }),
            [
                block(BlockKind::ListItem(kind::ListItem), [paragraph([text("parent")])]),
                block(BlockKind::ListItem(kind::ListItem), [paragraph([text("child")])]),
            ],
        )])
        .at(&[0, 1, 0], 2),
    )],
)]
#[case::enter_continues_bullet_list_at_item_end(
    // ```markdown
    // - alpha$$
    // ```
    Scenario::new([block(
        BlockKind::List(kind::List{
            kind: ListKind::Bullet,
            tight: true,
        }),
        [block(BlockKind::ListItem(kind::ListItem), [paragraph([text("alpha")])])],
    )])
    .at(&[0, 0, 0], 5),
    [(
        Command::Enter,
        // ```markdown
        // - alpha
        // - $$
        // ```
        Scenario::new([block(
            BlockKind::List(kind::List{
                kind: ListKind::Bullet,
                tight: true,
            }),
            [
                block(BlockKind::ListItem(kind::ListItem), [paragraph([text("alpha")])]),
                block(BlockKind::ListItem(kind::ListItem), [paragraph([])]),
            ],
        )])
        .at(&[0, 1, 0], 0),
    )],
)]
#[case::enter_splits_bullet_item_at_caret(
    // ```markdown
    // - ab$$CD
    // ```
    Scenario::new([block(
        BlockKind::List(kind::List{
            kind: ListKind::Bullet,
            tight: true,
        }),
        [block(BlockKind::ListItem(kind::ListItem), [paragraph([text("abCD")])])],
    )])
    .at(&[0, 0, 0], 2),
    [(
        Command::Enter,
        // ```markdown
        // - ab
        // - $$CD
        // ```
        Scenario::new([block(
            BlockKind::List(kind::List{
                kind: ListKind::Bullet,
                tight: true,
            }),
            [
                block(BlockKind::ListItem(kind::ListItem), [paragraph([text("ab")])]),
                block(BlockKind::ListItem(kind::ListItem), [paragraph([text("CD")])]),
            ],
        )])
        .at(&[0, 1, 0], 0),
    )],
)]
#[case::enter_exits_bullet_list_from_empty_final_item(
    // ```markdown
    // - alpha
    // - $$
    // ```
    Scenario::new([block(
        BlockKind::List(kind::List{
            kind: ListKind::Bullet,
            tight: true,
        }),
        [
            block(BlockKind::ListItem(kind::ListItem), [paragraph([text("alpha")])]),
            block(BlockKind::ListItem(kind::ListItem), [paragraph([])]),
        ],
    )]),
    [(
        Command::Enter,
        // ```markdown
        // - alpha
        //
        // $$
        // ```
        Scenario::new([
            block(
                BlockKind::List(kind::List{
                    kind: ListKind::Bullet,
                    tight: true,
                }),
                [block(BlockKind::ListItem(kind::ListItem), [paragraph([text("alpha")])])],
            ),
            paragraph([]),
        ])
        .at(&[1], 0),
    )],
)]
#[case::enter_at_start_of_bullet_item_inserts_empty_item_before_it(
    // ```markdown
    // - $$abcd
    // ```
    Scenario::new([block(
        BlockKind::List(kind::List{
            kind: ListKind::Bullet,
            tight: true,
        }),
        [block(BlockKind::ListItem(kind::ListItem), [paragraph([text("abcd")])])],
    )])
    .at(&[0, 0, 0], 0),
    [(
        Command::Enter,
        // ```markdown
        // -
        // - $$abcd
        // ```
        Scenario::new([block(
            BlockKind::List(kind::List{
                kind: ListKind::Bullet,
                tight: true,
            }),
            [
                block(BlockKind::ListItem(kind::ListItem), [paragraph([])]),
                block(BlockKind::ListItem(kind::ListItem), [paragraph([text("abcd")])]),
            ],
        )])
        .at(&[0, 1, 0], 0),
    )],
)]
#[case::backspace_at_bullet_start_after_plain_paragraph_removes_bullet(
    // ```markdown
    // before
    //
    // - $$abcd
    // ```
    Scenario::new([
        paragraph([text("before")]),
        block(
            BlockKind::List(kind::List{
                kind: ListKind::Bullet,
                tight: true,
            }),
            [block(BlockKind::ListItem(kind::ListItem), [paragraph([text("abcd")])])],
        ),
    ])
    .at(&[1, 0, 0], 0),
    [(
        Command::Backspace,
        // ```markdown
        // before
        //
        // $$abcd
        // ```
        Scenario::new([paragraph([text("before")]), paragraph([text("abcd")])]).at(&[1], 0),
    )],
)]
#[case::backspace_at_second_bullet_start_keeps_it_separate_as_plain_paragraph(
    // ```markdown
    // - before
    // - $$abcd
    // ```
    Scenario::new([block(
        BlockKind::List(kind::List{
            kind: ListKind::Bullet,
            tight: true,
        }),
        [
            block(BlockKind::ListItem(kind::ListItem), [paragraph([text("before")])]),
            block(BlockKind::ListItem(kind::ListItem), [paragraph([text("abcd")])]),
        ],
    )])
    .at(&[0, 1, 0], 0),
    [(
        Command::Backspace,
        // ```markdown
        // - before
        //
        // $$abcd
        // ```
        Scenario::new([
            block(
                BlockKind::List(kind::List{
                    kind: ListKind::Bullet,
                    tight: true,
                }),
                [block(BlockKind::ListItem(kind::ListItem), [paragraph([text("before")])])],
            ),
            paragraph([text("abcd")]),
        ])
        .at(&[1], 0),
    )],
)]
#[case::enter_at_nested_numbered_item_end_continues_nested_list(
    // ```markdown
    // 1. parent
    //    1. child$$
    // ```
    Scenario::new([block(
        BlockKind::List(kind::List{
            kind: ListKind::Ordered { start: 1 },
            tight: true,
        }),
        [block(
            BlockKind::ListItem(kind::ListItem),
            [
                paragraph([text("parent")]),
                block(
                    BlockKind::List(kind::List{
                        kind: ListKind::Ordered { start: 1 },
                        tight: true,
                    }),
                    [block(BlockKind::ListItem(kind::ListItem), [paragraph([text("child")])])],
                ),
            ],
        )],
    )])
    .at(&[0, 0, 1, 0, 0], 5),
    [(
        Command::Enter,
        // ```markdown
        // 1. parent
        //    1. child
        //    2. $$
        // ```
        Scenario::new([block(
            BlockKind::List(kind::List{
                kind: ListKind::Ordered { start: 1 },
                tight: true,
            }),
            [block(
                BlockKind::ListItem(kind::ListItem),
                [
                    paragraph([text("parent")]),
                    block(
                        BlockKind::List(kind::List{
                            kind: ListKind::Ordered { start: 1 },
                            tight: true,
                        }),
                        [
                            block(BlockKind::ListItem(kind::ListItem), [paragraph([text("child")])]),
                            block(BlockKind::ListItem(kind::ListItem), [paragraph([])]),
                        ],
                    ),
                ],
            )],
        )])
        .at(&[0, 0, 1, 1, 0], 0),
    )],
)]
#[case::enter_on_empty_nested_numbered_item_promotes_it_one_level(
    // ```markdown
    // 1. parent
    //    1. child
    //    2. $$
    // ```
    Scenario::new([block(
        BlockKind::List(kind::List{
            kind: ListKind::Ordered { start: 1 },
            tight: true,
        }),
        [block(
            BlockKind::ListItem(kind::ListItem),
            [
                paragraph([text("parent")]),
                block(
                    BlockKind::List(kind::List{
                        kind: ListKind::Ordered { start: 1 },
                        tight: true,
                    }),
                    [
                        block(BlockKind::ListItem(kind::ListItem), [paragraph([text("child")])]),
                        block(BlockKind::ListItem(kind::ListItem), [paragraph([])]),
                    ],
                ),
            ],
        )],
    )])
    .at(&[0, 0, 1, 1, 0], 0),
    [(
        Command::Enter,
        // ```markdown
        // 1. parent
        //    1. child
        // 2. $$
        // ```
        Scenario::new([block(
            BlockKind::List(kind::List{
                kind: ListKind::Ordered { start: 1 },
                tight: true,
            }),
            [
                block(
                    BlockKind::ListItem(kind::ListItem),
                    [
                        paragraph([text("parent")]),
                        block(
                            BlockKind::List(kind::List{
                                kind: ListKind::Ordered { start: 1 },
                                tight: true,
                            }),
                            [block(BlockKind::ListItem(kind::ListItem), [paragraph([text("child")])])],
                        ),
                    ],
                ),
                block(BlockKind::ListItem(kind::ListItem), [paragraph([])]),
            ],
        )])
        .at(&[0, 1, 0], 0),
    )],
)]
#[case::backspace_on_empty_middle_nested_numbered_item_splits_nested_list(
    // ```markdown
    // 1. parent
    //    1. child
    //    2. $$
    //    3. third
    // ```
    Scenario::new([block(
        BlockKind::List(kind::List{
            kind: ListKind::Ordered { start: 1 },
            tight: true,
        }),
        [block(
            BlockKind::ListItem(kind::ListItem),
            [
                paragraph([text("parent")]),
                block(
                    BlockKind::List(kind::List{
                        kind: ListKind::Ordered { start: 1 },
                        tight: true,
                    }),
                    [
                        block(BlockKind::ListItem(kind::ListItem), [paragraph([text("child")])]),
                        block(BlockKind::ListItem(kind::ListItem), [paragraph([])]),
                        block(BlockKind::ListItem(kind::ListItem), [paragraph([text("third")])]),
                    ],
                ),
            ],
        )],
    )])
    .at(&[0, 0, 1, 1, 0], 0),
    [(
        Command::Backspace,
        // ```markdown
        // 1. parent
        //    1. child
        //
        //    $$
        //
        //    1. third
        // ```
        Scenario::new([block(
            BlockKind::List(kind::List{
                kind: ListKind::Ordered { start: 1 },
                tight: true,
            }),
            [block(
                BlockKind::ListItem(kind::ListItem),
                [
                    paragraph([text("parent")]),
                    block(
                        BlockKind::List(kind::List{
                            kind: ListKind::Ordered { start: 1 },
                            tight: true,
                        }),
                        [block(BlockKind::ListItem(kind::ListItem), [paragraph([text("child")])])],
                    ),
                    paragraph([]),
                    block(
                        BlockKind::List(kind::List{
                            kind: ListKind::Ordered { start: 1 },
                            tight: true,
                        }),
                        [block(BlockKind::ListItem(kind::ListItem), [paragraph([text("third")])])],
                    ),
                ],
            )],
        )])
        .at(&[0, 0, 2], 0),
    )],
)]
#[case::enter_at_numbered_item_end_adds_next_item(
    // ```markdown
    // 1. first
    // 2. third$$
    // ```
    Scenario::new([block(
        BlockKind::List(kind::List{
            kind: ListKind::Ordered { start: 1 },
            tight: true,
        }),
        [
            block(BlockKind::ListItem(kind::ListItem), [paragraph([text("first")])]),
            block(BlockKind::ListItem(kind::ListItem), [paragraph([text("third")])]),
        ],
    )])
    .at(&[0, 1, 0], 5),
    [(
        Command::Enter,
        // ```markdown
        // 1. first
        // 2. third
        // 3. $$
        // ```
        Scenario::new([block(
            BlockKind::List(kind::List{
                kind: ListKind::Ordered { start: 1 },
                tight: true,
            }),
            [
                block(BlockKind::ListItem(kind::ListItem), [paragraph([text("first")])]),
                block(BlockKind::ListItem(kind::ListItem), [paragraph([text("third")])]),
                block(BlockKind::ListItem(kind::ListItem), [paragraph([])]),
            ],
        )])
        .at(&[0, 2, 0], 0),
    )],
)]
#[case::enter_on_empty_top_level_numbered_item_exits_list(
    // ```markdown
    // 1. first
    // 2. third
    // 3. $$
    // ```
    Scenario::new([block(
        BlockKind::List(kind::List{
            kind: ListKind::Ordered { start: 1 },
            tight: true,
        }),
        [
            block(BlockKind::ListItem(kind::ListItem), [paragraph([text("first")])]),
            block(BlockKind::ListItem(kind::ListItem), [paragraph([text("third")])]),
            block(BlockKind::ListItem(kind::ListItem), [paragraph([])]),
        ],
    )])
    .at(&[0, 2, 0], 0),
    [(
        Command::Enter,
        // ```markdown
        // 1. first
        // 2. third
        //
        // $$
        // ```
        Scenario::new([
            block(
                BlockKind::List(kind::List{
                    kind: ListKind::Ordered { start: 1 },
                    tight: true,
                }),
                [
                    block(BlockKind::ListItem(kind::ListItem), [paragraph([text("first")])]),
                    block(BlockKind::ListItem(kind::ListItem), [paragraph([text("third")])]),
                ],
            ),
            paragraph([]),
        ])
        .at(&[1], 0),
    )],
)]
fn scenario(#[case] input: Scenario, #[case] steps: impl IntoIterator<Item = (Command, Scenario)>) {
    run(input, steps);
}
