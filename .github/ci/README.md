# Test retention and auto-merge

On a pull request, `test-inventory` compares the exact base commit with the
proposed merge that the Rust and browser jobs test. Equality passes. Removing
a test, renaming one or adding an ignored test fails, even if the total grows.
To re-enable a test, remove its ignore attribute.

## Enabling automatic merges

After the workflow lands on `main`, a repository administrator can install
[the main ruleset](main-ruleset.json) once and enable GitHub auto-merge.
Review the rules before applying them. They require a PR for every update to
`main`, including updates by administrators. They impose no reviewer count.
Existing rules still apply. Check for an existing copy before creating one.

```sh
gh api 'repos/{owner}/{repo}/rulesets' --jq '.[].name'
gh api --method POST 'repos/{owner}/{repo}/rulesets' --input .github/ci/main-ruleset.json
gh api --method PATCH 'repos/{owner}/{repo}' -F allow_auto_merge=true
```

Update open branches so that they include this workflow. For each ready PR
that should merge automatically, select **Enable auto-merge** on GitHub while
checks are pending. GitHub waits for `rust`, `browser` and `test-inventory`
from GitHub Actions and any other branch requirements. If another PR lands
first, update the branch and let the checks rerun against the new base.
The workflow has read-only access and cannot merge PRs itself.

## Regression fixes

Use a branch under `fix/` or end the first commit subject with `(red)`.
Start with a test-only commit adding one or more failing Rust unit or
integration tests. Put the fix in subsequent commits. Keep the test commit
in the branch until merge. A squash merge is fine.

CI merges the first commit into the current base in a temporary directory.
Every new Rust unit or integration test in that commit must fail by name.
A build error, a crash or a passing test fails the gate. The proposed merge
must keep those cases enabled and pass the normal workspace test run.
If the test commit conflicts with the base, rebase the branch.

## Scope and local checks

The inventory includes all-feature workspace tests by package directory,
target kind, target name and test name. Rustdoc examples are counted per
source path and item, ignoring line numbers. The Python runner's registered
Playwright checks are counted by function name. The browser job also runs
the WASM contracts as a suite. Individual TypeScript assertions, standalone
examples and other feature combinations have no separate inventory.

Review test bodies and CI changes. The comparison cannot tell whether a
test was weakened or whether the first commit contains only test changes.
Treat intentional test renames as changes to this policy.

Run these commands on Linux with the workspace toolchain and SQLite headers.
The last command accepts an optional third checkout for the Red stage.

```sh
python3 -B -m unittest discover -s .github/ci -p 'check_*.py'
python3 -B .github/ci/test_inventory.py /path/to/base /path/to/merge
```
