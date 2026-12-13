from collections import Counter
from types import SimpleNamespace
import unittest
from unittest.mock import patch

from test_inventory import compare, names, prove_red


SUITE = ("crates/editor", "lib", "editor")
A = (SUITE, "tests::a")
B = (SUITE, "tests::b")


def inventory(*tests, ignored=()):
    return Counter(tests), Counter(ignored), {SUITE: (".", "tests")}


class InventoryTests(unittest.TestCase):
    def test_same_size_substitution_and_cross_package_collision(self):
        for replacement in [B, (("crates/other", "lib", "editor"), A[1])]:
            with self.assertRaisesRegex(ValueError, "Removed"):
                compare(inventory(A), inventory(replacement))

    def test_addition_and_unignore(self):
        self.assertEqual(compare(inventory(A, ignored=[A]), inventory(A, B)), {B: 1})

    def test_ignore_is_per_test(self):
        with self.assertRaisesRegex(ValueError, "Newly ignored"):
            compare(inventory(A, B, ignored=[A]), inventory(A, B, ignored=[B]))

    def test_doc_examples_keep_multiplicity_across_line_moves(self):
        listing = ("src/lib.rs - f (line 2): test\nsrc/lib.rs - f (line 7): test\n"
                   "2 tests, 0 benchmarks\nall doctests ran in 1.5s\n")
        self.assertEqual(names(listing), {"src/lib.rs - f": 2})
        with self.assertRaises(ValueError):
            names(listing.replace("2 tests", "3 tests"))

    @patch("test_inventory.subprocess.run")
    def test_red_requires_a_real_failure_in_the_added_case(self, run):
        for status, message in [(0, "ok"), (101, "test tests::a ... FAILED"), (1, "crash")]:
            run.return_value = SimpleNamespace(returncode=status, stdout=message)
            with self.assertRaises(ValueError):
                prove_red(inventory(A), inventory(A, B))
        run.return_value = SimpleNamespace(returncode=101, stdout="test tests::b ... FAILED")
        prove_red(inventory(A), inventory(A, B))

    def test_missing_listing_fails_closed(self):
        with self.assertRaises(ValueError):
            names("")

    def test_empty_red(self):
        with self.assertRaisesRegex(ValueError, "must add"):
            prove_red(inventory(A), inventory(A))
