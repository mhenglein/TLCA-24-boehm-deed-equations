"""Cross-check C136 against partial injective application tables."""
from __future__ import annotations

from itertools import combinations, combinations_with_replacement, product
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "experiments"))
from point_stock import basis, row_basis

I = (0,)
L = ((0,),)
TERMS = (0, 1) + tuple(product((0, 1), (0, 1, I)))
PAIRS = tuple(combinations(TERMS, 2))


def tiny_theories():
    """All bits on two stock letters and one-level applications.

    A product may equal a stock letter. Distinct argument pairs
    cannot give the same product. Products outside the two stock
    letters are then determined up to renaming.
    """
    for values in ((0, 0), (0, 1)):
        targets = sorted(set(values))
        keys = list(product(targets, targets + [I]))
        for entries in product([None] + keys, repeat=len(targets)):
            table = {e: t for e, t in zip(entries, targets) if e is not None}
            if len(table) != sum(e is not None for e in entries):
                continue
            v = {0: values[0], 1: values[1], I: I}
            for s, t in TERMS[2:]:
                pair = (v[s], v[t])
                v[s, t] = table.get(pair, pair)
            yield {p for p in PAIRS if v[p[0]] == v[p[1]]}


class StockTests(unittest.TestCase):
    def test_all_pairs_of_premises(self):
        theories = list(tiny_theories())
        self.assertEqual(len(theories), 46)
        for p, q in combinations_with_replacement(PAIRS, 2):
            models = [t for t in theories if p in t and q in t]
            b = row_basis(2, [p, q])
            if not models:
                self.assertIsNone(b)
                continue
            expected = set.intersection(*models)
            self.assertIn(expected, models)
            self.assertEqual({z for z in PAIRS if b.equal(*z)}, expected)
            self.assertIsNotNone(row_basis(2, [p, q], set(PAIRS) - expected))

    def test_cyclic_and_alias(self):
        b = basis(3, [(0, (1, I)), (1, (2, L)), (0, 2)])
        self.assertEqual(len(b.rules), 2)
        self.assertTrue(b.equal(2, ((((0, L), I), L), I)))
        self.assertFalse(b.equal(1, (2, I)))
        self.assertIsNone(basis(2, [(0, (0, I)), (0, (0, L))]))

    def test_nonoverlap_after_saturation(self):
        b = basis(2, [(0, ((0, I), I)), (1, (0, I))])
        self.assertEqual(b.rules, {("s1", I): "s0", ("s0", I): "s1"})
        self.assertTrue(b.equal(((1, I),), (2,)))
        self.assertIsNone(basis(2, [(0, ((0, I), I)), (1, (0, I))],
                                [((1, I), 0)]))

    def test_scopes_and_injection(self):
        self.assertIsNone(basis(1, [((1,), ((1, 0),))]))
        self.assertIsNone(basis(1, [(0, (0, 1))]))  # free observer
        self.assertIsNone(basis(2, [(0, I)]))
        self.assertIsNone(basis(0, [(0, 1)]))
        self.assertIsNotNone(basis(0, [], [(0, 1)]))
        b = basis(2, [((((1, 2),),), (((1, 3),),))])
        self.assertTrue(b.equal(0, 1))
        self.assertFalse(b.equal(((0,),), ((1,),)))
        b = basis(1, [(0, (0, ((0, 1),)))])
        self.assertTrue(b.equal((1,), ((1, ((0, 2),)),)))
        self.assertFalse(b.equal((1,), ((1, ((0, 1),)),)))

    def test_actual_arity(self):
        self.assertIsNotNone(row_basis(1, [(0, (0, I))]))
        for bad in (True, -1, 2, (0,), (0, (3,)), (0, ()), (0, (I, 0))):
            with self.assertRaises(ValueError):
                row_basis(2, [], [(0, bad)])
        with self.assertRaises(ValueError):
            row_basis(0)
        with self.assertRaises(ValueError):
            basis(-1)
