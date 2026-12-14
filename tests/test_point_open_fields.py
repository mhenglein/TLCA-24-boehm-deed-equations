"""Finite checks on the marker and the data at a positional cut, C157–158."""

import importlib.util
from itertools import permutations, product
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "experiments"))
from point_widths import System

_check = Path(__file__).resolve().parents[1] / "experiments/open-inputs/check.py"
_spec = importlib.util.spec_from_file_location("named", _check)
named = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(named)
app, lam, I = named.app, named.lam, named.I


def nf(t, limit=160):
    for _ in range(limit):
        step = named.step(t)
        if step is None:
            return t
        t = step
    raise AssertionError("UNKNOWN: beta budget exhausted")


def replace(t, head, x, y):
    if isinstance(t, str):
        return t
    if len(t) == 3:
        return lam([t[1]], replace(t[2], head, x, y))
    if t[0] == head and named.alpha(t[1]) == named.alpha(x):
        return y  # Closed y in these cases.
    return tuple(replace(u, head, x, y) for u in t)


def vector(n):
    a = [f"input{i}" for i in range(n)]
    return lam(a + ["selector"], app("selector", *a))


def theta(q, order):
    a = [f"var{i}" for i in range(len(order))]
    return lam(a, app(q, *(a[i] for i in order)))


def see(t, n, same):
    a = vector(13)
    data = [a] * n
    f = lam("r", app("f", "r", app("v", app("r", *data))))
    g = theta("g", [0])
    if same:
        t = named.subst(t, "q", "p")
    else:
        t = named.subst(t, "q", g)
    raw = nf(app(named.subst(t, "p", f), *data))
    test = replace(raw, "f", a, lam("_", a)) if same else replace(raw, "g", a, a)
    return named.alpha(nf(test)) == named.alpha(nf(app(*data)))


class OpenFields(unittest.TestCase):
    def test_marker(self):
        for same in (False, True):
            for n in (1, 2, 3):
                for order in permutations(range(n)):
                    t = theta("q", order)
                    self.assertTrue(see(t, n, same))
                for t in ("external", app("p", "external"), lam("x", app("q", "x", "a")),
                          lam("x", app("q", app("x", "outside"))),
                          lam("xy", app("q", "x", app("y", "a")))):
                    self.assertFalse(see(t, n, same))
            self.assertTrue(see("q", 1, same))
            # An extra success, different from the requested literal packet.
            t = lam("x", app("q", theta("x", [0])))
            self.assertTrue(see(t, 1, same))
            self.assertIs(named.compare(t, theta("q", [0]), 30), False)

    def test_permutation(self):
        for i in (1, 2, 3):
            a = [f"arg{j}" for j in range(i)]
            fwd = lam(a, app("f", a[-1], *a[:-1]))
            d = vector(i)
            inv = lam([a[-1], *a[:-1]], app(d, *a))
            for k in range(5):
                perm = [i-1, *range(i-1), *range(i, k)]
                before = theta("p", range(k))
                rendered = named.subst(before, "p", fwd)
                self.assertIs(named.compare(rendered, theta("f", perm), 30), True)
                actual = named.subst(rendered, "f", inv)
                self.assertIs(named.compare(actual, named.subst(before, "p", d), 50), True)
            for l in range(5):
                ordinary = app("p", *[f"local{j}" for j in range(l)])
                test = named.subst(named.subst(ordinary, "p", fwd), "f", inv)
                self.assertIs(named.compare(test, named.subst(ordinary, "p", d), 40), True)

    def test_fixed_reading(self):
        # Restore through an exposed value, a self call, and a marked call.
        for i, k, extra in product(range(1, 4), range(3), range(3)):
            d = vector(i)
            before = [f"b{j}" for j in range(i-1)]
            after = ["end"] * extra
            for v in (theta(d, range(k)), I, vector(7)):
                curried = lam(before, app(d, *before, v))
                raw = app(d, *before, v, *after)
                self.assertIs(named.compare(app(curried, *before, *after), raw, 60), True)

    def test_original_inputs(self):
        for arity in (2, 3):
            xs = ["a", *[f"tail{j}" for j in range(arity-2)], "b"]
            row = lam("r", app("r", *xs))
            markers = [lam(xs, x) for x in xs]
            for end in (I, named.J):
                inner = app("a", app("p", "q", "b"), app("p", "p", "b"),
                            app("p", "q", I, "r", app("b", "b"), "q", "b"), end)
                body = app("b", lam("pqr", inner))
                original = lam(xs, body)
                self.assertFalse(named.free(original))
                self.assertIsNone(named.step(original))
                code = lam("s", app(original, *(app("s", marker) for marker in markers)))
                self.assertIs(named.compare(app(code, row), body, 200), True)
                vals = [I] * (arity-1) + [named.K]
                deed = lam("r", app("r", *vals))
                self.assertTrue(named.clean(deed))
                self.assertIs(named.compare(app(code, deed), app(original, *vals), 200), True)

    def test_earlier_application(self):
        for n in (2, 7, 17):
            call = app("p", app("p", theta("q", [0])), vector(n))
            t = tuple(named.alpha(t, ("p", "q")) for t in ("p", "q", call))
            law = System([(2, t)])
            for v, expected in [(vector(n), True), (theta("h", range(n)), False)]:
                goal = tuple(named.alpha(t, ("y", "h")) for t in (I, "y", app("y", v)))
                self.assertEqual(law.forces(2, goal), expected)
