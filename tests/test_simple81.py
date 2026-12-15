"""Independent named terms, beta reductions and characterizations for E003."""
import importlib.util
import json
from itertools import product
from pathlib import Path
import sys
import unittest

BASE = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(BASE / "experiments"))
import simple81 as testbed

spec = importlib.util.spec_from_file_location("named", BASE / "experiments/open-inputs/check.py")
named = importlib.util.module_from_spec(spec)
spec.loader.exec_module(named)
app, lam = named.app, named.lam


def source(d):
    def eta(n):
        return ["b", lam("w", app("b", "w")), lam("xy", app("b", "x", "y"))][n]

    i, j, k, l = map(eta, d)
    return (app("b", lam("u", app("a", "u", i, app("u", j))),
                lam("rts", app("a", "r", "s", "t"))),
            app("b", lam("u", app("a", k, "u", app("u", l))),
                lam("rts", app("a", "t", "s", "r"))))


def reduce_named(t):
    for _ in range(50):
        nxt = named.step(t)
        if nxt is None:
            return t
        t = nxt
    raise AssertionError("UNKNOWN: named reduction cutoff")


def named_calls(d, order):
    b = "o" if not order else lam("f", app("o", app("f", "o")))
    result = []
    for side in source(d):
        tested = reduce_named(app(lam("ab", side), "reader", b))
        field = tested[0][1]
        local = () if order else ("u",)
        if not order:
            field = field[2]
        result.append(tuple(named.alpha(arg, local + ("reader", "o"))
                            for arg in (field[0][0][1], field[0][1], field[1])))
    return tuple(result)


class LowerOrders(unittest.TestCase):
    def test_handoff_and_substitution(self):
        for d in product(range(3), repeat=4):
            for n in [2, 3, 6]:
                names = ("b",) + tuple(f"unused{i}" for i in range(n-2)) + ("a",)
                pair = tuple(named.alpha(side, names) for side in source(d))
                self.assertEqual(pair, testbed.bodies(d, n))
                self.assertEqual(testbed.point_syntax.profile(pair), {0: 2})
                self.assertIsNone(testbed.point_syntax.minimum(n, pair))
            for order in (0, 1):
                self.assertEqual(named_calls(d, order), testbed.read_calls(testbed.bodies(d), order))

    def test_rigid_all_inner_targets(self):
        for d in testbed.VECTORS:
            calls = named_calls(d, 0)
            for p, q in product(range(3), repeat=2):
                expected = d[1] == d[3] if p == q else (d[1], d[3]) == (p, q)
                self.assertEqual(testbed.rigid_bit(calls, p, q), expected, (d, p, q))

    def test_all_order_one_pairs(self):
        rows = {d: named_calls(d, 1) for d in testbed.VECTORS}
        masks = {d: {i for i, x in enumerate(d) if x == 2} for d in rows}
        for d, other in product(rows, repeat=2):
            self.assertEqual(testbed.one_bit(rows[d], rows[other]), masks[d] == masks[other])

    def test_shift_and_closed_tail(self):
        for i, k in product(range(2), repeat=2):
            calls = named_calls((i, 0, k, 1), 0)
            for a, b in product(range(2), repeat=2):
                self.assertEqual(testbed.direct_bit(calls, a, b), (i, k) == (a, b))
        for d in ((0, 0, 0, 0), (2, 0, 0, 1), (0, 0, 2, 1)):
            with self.assertRaisesRegex(ValueError, "C202"):
                testbed.direct_bit(named_calls(d, 0), 0, 0)

    def test_malformed_symmetry(self):
        left, right = testbed.bodies((0, 0, 0, 1))
        for order in (0, 1):
            with self.assertRaisesRegex(ValueError, "symmetry"):
                testbed.read_calls((left, (right[0], left[1])), order)

    def test_table(self):
        data = json.loads((BASE / "results/simple81.json").read_text())
        self.assertEqual(data, testbed.report())
        self.assertEqual(len(set(map(testbed.bodies, testbed.VECTORS))), 81)
        self.assertEqual([row[0] for row in data["rows"]],
                         ["".join(d) for d in product("012", repeat=4)])
        self.assertEqual(data["counts"], {"SEPARATED": 80, "IDENTICAL": 1})
        reading = {"0001": "00", "0011": "11", "1001": "11", "1011": "11"}
        for key, rigid, one, direct, result in data["rows"]:
            self.assertEqual(rigid, "00" if key[1::2] == "01" else "11")
            self.assertEqual(one, "11" if "2" in key else "00")
            self.assertEqual(direct, reading.get(key, "--"))
            self.assertEqual(result, "IDENTICAL" if key == "0001" else "SEPARATED")


if __name__ == "__main__":
    unittest.main()
