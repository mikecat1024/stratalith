#!/usr/bin/env bash
# Actions checks out GitHub's proposed merge, not the topic branch.
set -euo pipefail
test "$(git rev-parse HEAD^1)" = "$BASE"
test "$(git rev-parse HEAD^2)" = "$HEAD_SHA"
tmp=$(mktemp -d)
mkdir "$tmp/base"
git archive "$BASE" | tar -x -C "$tmp/base"

args=("$tmp/base" "$PWD")
first=$(git rev-list --first-parent --reverse "$BASE..$HEAD_SHA" | sed -n '1p')
subject=$(git show -s --format=%s "$first")
if [[ "$GITHUB_HEAD_REF" == fix/* || "$subject" == *"(red)" ]]; then
    # Replay the test commit against the same base used for Green.
    git merge-base --is-ancestor "$first^" "$BASE"
    tree=$(git merge-tree --write-tree "$BASE" "$first")
    mkdir "$tmp/red"
    git archive "$tree" | tar -x -C "$tmp/red"
    args+=("$tmp/red")
fi

# Use the base's comparison logic after its initial rollout.
checker=.github/ci/test_inventory.py
if [[ -f "$tmp/base/$checker" ]]; then
    checker="$tmp/base/$checker"
fi
python3 -B "$checker" "${args[@]}"
