"""Compare discovered tests in the base and the proposed merge, with optional Red."""
import argparse
import ast
from collections import Counter
import json
import os
from pathlib import Path
import re
import subprocess

CARGO = ("cargo", "test", "--workspace", "--locked", "--all-features")


def output(root, *command):
    return subprocess.check_output(command, cwd=root, text=True)


def names(listing):
    tests = Counter()
    total = 0
    summaries = 0
    for line in listing.splitlines():
        if line.endswith(": test"):
            # rustdoc appends source lines. Moving prose must not rename a test.
            name = re.sub(r" \(line \d+\)$", "", line.removesuffix(": test"))
            tests[name] += 1
        elif match := re.fullmatch(r"(\d+) tests?, \d+ benchmarks?", line):
            total += int(match[1])
            summaries += 1
        elif line and not line.endswith(": benchmark") and not line.startswith("all doctests ran in "):
            raise ValueError(f"Unexpected test listing: {line!r}")
    if not summaries or total != tests.total():
        raise ValueError("Incomplete test listing")
    return tests


def browser_checks(root):
    # Count checks actually registered with the Playwright runner.
    tree = ast.parse((root / "example/web/test/run.py").read_text())
    for loop in ast.walk(tree):
        if (isinstance(loop, ast.For) and isinstance(loop.target, ast.Name)
                and loop.target.id == "check"):
            return Counter(item.id for item in loop.iter.elts)
    raise ValueError("Cannot find Playwright check registration")


def inventory(root):
    artifacts = output(root, *CARGO, "--no-run", "--message-format=json")
    tests, ignored, binaries = Counter(), Counter(), {}
    for line in artifacts.splitlines():
        item = json.loads(line)
        if not item.get("executable") or not item["profile"]["test"]:
            continue
        target = item["target"]
        package = Path(item["manifest_path"]).parent
        suite = (str(package.relative_to(root)), target["kind"][0], target["name"])
        if suite in binaries:
            raise ValueError(f"Duplicate suite {suite}")
        exe = item["executable"]
        binaries[suite] = (package, exe)
        for counter, flags in [(tests, []), (ignored, ["--ignored"])]:
            for name, count in names(output(package, exe, "--list", *flags)).items():
                counter[suite, name] = count
    if not tests:
        raise ValueError("No Rust tests discovered")
    for counter, flags in [(tests, []), (ignored, ["--ignored"])]:
        for name, count in names(output(root, *CARGO, "--doc", "--", "--list", *flags)).items():
            counter[("rustdoc",), name] = count
    for name, count in browser_checks(root).items():
        tests[("browser",), name] = count
    print(f"{root.name}: {tests.total()} tests, {ignored.total()} ignored", flush=True)
    return tests, ignored, binaries


def compare(before, after):
    old, skipped, _ = before
    new, ignored, _ = after
    errors = []
    for label, delta in [("Removed", old - new), ("Newly ignored", ignored - skipped)]:
        for (suite, name), count in sorted(delta.items()):
            errors.append(f"{label}: {'/'.join(suite)} {name} ({count})")
    if errors:
        raise ValueError("\n".join(errors))
    return new - old


def prove_red(before, red):
    additions = compare(before, red)
    binaries = red[2]
    cases = [(suite, name) for suite, name in additions if suite in binaries]
    if not cases:
        raise ValueError("Red must add at least one Rust unit or integration test")
    for suite, name in cases:
        package, exe = binaries[suite]
        run = subprocess.run([exe, "--exact", name], cwd=package, text=True, stdout=subprocess.PIPE)
        if run.returncode != 101 or f"test {name} ... FAILED" not in run.stdout.splitlines():
            raise ValueError(f"Expected a failing test in Red: {name}\n{run.stdout}")
        print(f"Confirmed Red: {name}")


def main(base, candidate, red):
    before = inventory(base)
    after = inventory(candidate)
    added = compare(before, after)
    print(f"Added {added.total()} tests")
    if red:
        failing = inventory(red)
        compare(failing, after)
        prove_red(before, failing)


if __name__ == "__main__":
    # Proc-macro test binaries dynamically link the toolchain standard library.
    libdir = output(".", "rustc", "--print", "target-libdir").strip()
    os.environ["LD_LIBRARY_PATH"] = os.pathsep.join(
        filter(None, [libdir, os.getenv("LD_LIBRARY_PATH")])
    )
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("base", type=Path)
    parser.add_argument("candidate", type=Path)
    parser.add_argument("red", type=Path, nargs="?")
    args = parser.parse_args()
    main(args.base.resolve(), args.candidate.resolve(), args.red and args.red.resolve())
