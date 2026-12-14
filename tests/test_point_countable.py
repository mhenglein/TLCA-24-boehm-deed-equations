"""Finite C121 checks. No execution of the unbounded reader."""
from __future__ import annotations

import importlib.util
from pathlib import Path
import sys
import unittest

EXPERIMENTS = Path(__file__).resolve().parents[1] / "experiments"
sys.path.insert(0, str(EXPERIMENTS))
import point_countable as query
import point_syntax as syntax
from point_widths import System

_spec = importlib.util.spec_from_file_location("named", EXPERIMENTS / "open-inputs/check.py")
named = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(named)
lam, app = named.lam, named.app


def scott(i):
    body = "z" if i == 0 else app("s", scott(i-1), named.I)
    return lam("zsc", app("c", body))


def read(t, values, local=()):
    if isinstance(t, int):
        return (local + values)[t]
    if len(t) == 1:
        b = f"h{len(local)}"
        return lam([b], read(t[0], values, (b, *local)))
    return app(*(read(u, values, local) for u in t))


class CountableTests(unittest.TestCase):
    def test_translation_by_substitution(self):
        # Interpret the source candidate by a lambda term calling a free head.
        # Compare with the emitted syntax by the independent named reducer.
        for m in (1, 2, 4):
            fields = [f"d{j}" for j in range(m)]
            code = m + 1
            data = lam("k", app("k", scott(code), *fields))
            repl = lam(fields + ["t"], app("a", data, "t"))
            for n in (1, 2, 5):
                others = tuple(f"tail{j}" for j in range(n-1))
                a = n - 1
                full = a
                for i in range(m + 1):
                    full = (full, i % n)
                tests = (a, (a, 0), full, (full, full), ((n, (0, n)),),
                         ((((n+1, ((0, n+2),)), 1),),), query.I)
                for t in tests:
                    lhs, rhs = query.translate(code, m, n, (t, query.I))
                    syntax._check_equations(n, (lhs, rhs))
                    original = read(t, others + (repl,))
                    expected = app("a", original, named.I)
                    actual = read(lhs, others + ("a",))
                    self.assertIsNone(named.step(actual))
                    self.assertIs(named.compare(expected, actual, 200), True)

    def test_independent_indices(self):
        i, l = query.I, (query.I,)
        nums = tuple(query.numeral(j) for j in range(6))
        for code, term in enumerate(nums):
            self.assertEqual(term, named.alpha(scott(code)))
        for mask in range(32):
            members = {0, *(j+1 for j in range(5) if mask & (1 << j))}
            laws = System([(1, (0, (0, nums[j]))) for j in sorted(members)])
            for j, num in enumerate(nums):
                # b (lambda x. a x (x num) t) at common arity 2
                sides = tuple((0, ((((2, 0), (0, num)), t),)) for t in (i, l))
                syntax._check_equations(2, sides)
                self.assertEqual(laws.common(2, sides), j in members)
                self.assertEqual(laws.forces(1, (0, (0, num))), j in members)

    def test_finite_queries(self):
        all_sets = [{j for j in range(4) if mask & (1 << j)} for mask in range(16)]
        models = [(s, System([(1, (0, (0, query.numeral(i))))
                              for i in [0] + [j+1 for j in s]])) for s in all_sets]
        for n in (1, 3):
            for required in [None, *all_sets]:
                pair = query.realize(n, required)
                syntax._check_equations(n, pair)
                for t in pair:
                    whole = lam([f"x{j}" for j in reversed(range(n))],
                                read(t, tuple(f"x{j}" for j in range(n))))
                    self.assertTrue(named.clean(whole))
                    self.assertFalse(named.free(whole))
                    self.assertIsNone(named.step(whole))
                self.assertEqual(query.requirements(n, pair), required)
                for s, model in models:
                    self.assertEqual(model.common(n, pair),
                                     required is not None and required <= s)

        def cross(p, q):
            return tuple((((1, p), q), t) for t in (query.I, (query.I,)))

        u, v = cross(0, (0, query.numeral(2)))
        nested = (cross(u, (v, query.numeral(4))), cross(1, 0), cross(0, 1),
                  cross(0, (0, query.I)), cross(0, (0, query.numeral(0))),
                  cross((1, 0), v), (u, (v, 0)), cross(u, (v, (query.I,))))
        self.assertEqual(query.requirements(2, nested[0]), {1, 3})
        for pair in nested:
            r = query.requirements(2, pair)
            for s, model in models:
                self.assertEqual(model.common(2, pair), r is not None and r <= s)

    def test_promises(self):
        for bad in ((-1, 1, 2, (0, 1)), (1, 0, 2, (0, 0)), (1, 1, False, (0, 0)),
                    (1, 1, 2, (1,)), (1, 1, 2, (2, 0)), (1, 1, 2, ((query.I, 1), 0))):
            with self.assertRaises(ValueError):
                query.translate(*bad)


if __name__ == "__main__":
    unittest.main()
