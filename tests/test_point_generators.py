"""Finite regressions for C142–C144, including literal marker applications."""
from itertools import product
import importlib.util
from pathlib import Path
import sys
import unittest

EXPERIMENTS = Path(__file__).resolve().parents[1] / "experiments"
sys.path.insert(0, str(EXPERIMENTS))
from point_generators import original

_spec = importlib.util.spec_from_file_location("named", EXPERIMENTS / "open-inputs/check.py")
named = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(named)
app, lam, I, L = named.app, named.lam, named.I, named.J


def packet(n, t):
    return lam([f"d{i}" for i in range(n)] + ["z"], app("z", t))


def pair(bodies, scope=("b", "a")):
    return tuple(named.alpha(t, scope) for t in bodies)


def controls(*data):
    return tuple(app("a", *data, c) for c in (I, L))


class GeneratorTests(unittest.TestCase):
    def test_marker_images(self):
        for m, n in product((2, 3, 6), range(6)):
            xs = ["a", *(f"v{i}" for i in range(m-2)), "b"]
            markers = [lam(xs, x) for x in xs]
            t = packet(n, "b")
            inner = controls("p", app("p", t))
            ternary = tuple(app("a", lam("p", w), I, I) for w in inner)
            for bodies, public in ((ternary, None), (controls(t), set())):
                eq = pair(bodies, tuple(reversed(xs)))
                self.assertFalse(original(m, eq, public=public))
                if public is not None:
                    self.assertTrue(original(m, eq, public={n}))
                for u in bodies:
                    closed = lam(xs, u)
                    self.assertFalse(named.free(closed))
                    self.assertTrue(named.clean(closed))
                    self.assertIsNone(named.step(closed))
                    raw = lam("s", app(closed, *(app("s", c) for c in markers)))
                    # Compare the symbolic readings before any X is used.
                    row = lam("r", app("r", *xs))
                    self.assertIs(named.compare(app(raw, row), u, 300), True)
                    # Also check a closed deed through the raw code.
                    values = [named.K, *([I] * (m-2)), L]
                    deed = lam("r", app("r", *values))
                    self.assertTrue(named.clean(deed))
                    self.assertIs(named.compare(app(raw, deed), app(closed, *values), 300), True)

    def test_projection(self):
        for n in range(5):
            ds = [packet(n, x) for x in ("b", app("b", I), lam("q", app("q", "b")))]
            ds += [lam("z", app("z", "z", "b")), lam("z", app("z", app("b", "z"))),
                   lam("xz", app("z", lam("y", app("b", "x")))), "b"]
            for d, j in product(ds, range(5)):
                trial = packet(j, app(d, *([I] * (j+1))))
                ref = named.compare(d, trial, 100)
                self.assertIsNotNone(ref)
                self.assertEqual(original(2, pair(controls(d)), public={j}), ref)
        # A name bound outside the packet can be free in its payload.
        for t, expected in [("p", True), ("z", False)]:
            d = lam("z", app("z", app("p", t)))
            eq = pair([app("b", lam("p", x)) for x in controls(d)])
            self.assertEqual(original(2, eq, public={0}), expected)

    def test_switches(self):
        for p, v, expected in [(I, "b", True), ("a", "b", True),
                               ("b", app("b", "b"), False), ("b", app("b", "a"), True),
                               ("b", app("b", app("a", "b")), False),
                               ("b", app("b", lam("y", app("y", "y"))), True)]:
            self.assertEqual(original(2, pair(controls(p, v))), expected)
        # Recursive equality of operators must be tested before a local crossing.
        for s, answer in [(I, True), (packet(0, "b"), False)]:
            a, b = controls("b", app("b", s))
            eq = pair(controls(a, app(b, I)))
            self.assertEqual(original(2, eq), answer)
            self.assertEqual(original(2, eq[::-1]), answer)
        # Partial and excess calls, with an internal eta redex.
        for public in (None, set()):
            q = app("a", "b")
            eq = pair([app("b", q), app("b", lam("x", app(q, "x")))])
            self.assertTrue(original(2, eq, public=public))
            full = controls(I, I) if public is None else controls(I)
            self.assertTrue(original(2, pair([app(x, "b") for x in full]), public=public))
            self.assertFalse(original(2, pair([app(x, v) for x, v in zip(full, (I, L))]),
                                      public=public))

    def test_promises(self):
        for m, eq in [(0, (0, 0)), (2, (2, 0)), (2, (0, (0,))), (2, (0, ((0,), 1)))]:
            with self.assertRaises(ValueError):
                original(m, eq)
        for invalid in ((False,), (-1,), ("1",)):
            with self.assertRaises(ValueError):
                original(1, (0, 0), public=invalid)
