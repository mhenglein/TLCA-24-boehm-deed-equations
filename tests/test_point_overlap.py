"""Finite literal checks for C159–C163. No timeout is a negative result."""

import importlib.util
from itertools import product
from pathlib import Path
import unittest

_check = Path(__file__).resolve().parents[1] / "experiments/open-inputs/check.py"
_spec = importlib.util.spec_from_file_location("named", _check)
named = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(named)
app, lam, I, K = named.app, named.lam, named.I, named.K
L = lam("w", I)
delta = lam("x", app("x", "x"))
omega = app(delta, delta)


def eta(t, n=1):
    xs = [f"eta{i}" for i in range(n)]
    return lam(xs, app(t, *xs))


def encode(t, d):
    if isinstance(t, str):
        return t
    if len(t) == 3:
        return lam([t[1]], encode(t[2], d))
    return app(d, encode(t[0], d), app(d, encode(t[1], d)))


def delay(t):
    return lam(["delay"], encode(t, "delay"))


def two(m, n):
    return lam("d", app("d", lam("j", K), named.J, delay(m), delay(n), app("d", I)))


def pair(u, v):
    return lam(["sel"], app("sel", u, v))


def count_eta(t):
    if isinstance(t, str):
        return 0
    if len(t) == 2:
        return count_eta(t[0]) + count_eta(t[1])
    _, x, b = t
    return count_eta(b) + int(len(b) == 2 and not isinstance(b, str)
                              and b[1] == x and x not in named.free(b[0]))


def z(c):
    return lam("uv", app(c, "v"))


def overlaps(r, y, p, q, c):
    return (named.compare(app(r, y), eta(p, 2), 140),
            named.compare(app(r, eta(y), z(c)), eta(q), 140))


class Overlap(unittest.TestCase):
    def test_mixed(self):
        self.assertEqual(overlaps(eta("x", 3), "y", eta(app("x", "y")),
                                  app("x", eta("y"), z("c")), "c"), (True, True))
        p = lam("u", app("u", I))
        delayed = lam("huv", app("h", encode(app(I, p), "h"), "u", "v"))
        self.assertIsNone(named.step(delayed))
        self.assertEqual(overlaps(delayed, I, p, "c", "c"), (True, True))
        # The omitted escape in the preliminary disjunction.
        r, p = lam("xuv", app("t", "v")), lam("u", "t")
        self.assertEqual(overlaps(r, I, p, eta("t"), "c"), (True, True))
        self.assertIs(named.compare(app(p, z("c")), eta("t"), 30), False)

    def test_separate_rows(self):
        # Reduce only the head contraction to expose the exact frozen label.
        for label, other in product((I, L, K), repeat=2):
            forge = lam("v", app("v", "v", label))
            reduced = named.step(app(forge, delta))
            self.assertEqual(named.alpha(reduced) == named.alpha(app(omega, other)),
                             label == other)

    def test_compilation(self):
        for m, n in product((I, "a", app("b", I), pair("a", eta("b"))), repeat=2):
            program = two(m, n)
            self.assertTrue(named.clean(program))
            self.assertIsNone(named.step(program))
            self.assertIs(named.compare(app(program, I), m, 90), True)
            self.assertIs(named.compare(app(program, L), n, 90), True)

    def check_wrappers(self, xs, bodies, counts):
        markers = [lam(xs, x) for x in xs]
        row = lam("r", app("r", *xs))
        vals = [I] * (len(xs)-1) + [K]
        deed = lam("r", app("r", *vals))
        self.assertTrue(named.clean(deed))
        for body, count in zip(bodies, counts, strict=True):
            term = lam(xs, body)
            self.assertEqual(named.free(body), set(xs))
            self.assertFalse(named.free(term))
            self.assertEqual(len(body), 2)
            self.assertIsNone(named.step(term))
            self.assertEqual(count_eta(body), count)
            self.assertEqual(count_eta(term), count)
            raw = lam("s", app(term, *(app("s", tag) for tag in markers)))
            self.assertIs(named.compare(app(raw, row), body, 600), True)
            # Reduce only at the decoder. The supplied program may diverge.
            fields = [app(deed, tag) for tag in markers]
            self.assertEqual(named.alpha(named.step(app(raw, deed))), named.alpha(app(term, *fields)))
            for field, val in zip(fields, vals, strict=True):
                self.assertIs(named.compare(field, val, 40), True)

    def test_fixed_switch(self):
        bodies = [app("b", lam("y", app("a", "y", app("y", I), t))) for t in ("b", eta("b"))]
        targets = [app("b", app("a", delay(I), I, t)) for t in ("b", eta("b"))]
        self.check_wrappers(["a", "b"], bodies + targets, [0, 1, 0, 1])

    def test_fixed_pair(self):
        for n in (0, 1, 3):
            middle = [f"x{i}" for i in range(n)]
            xs = ["a", *middle, "b"]
            outer = app("b", *middle)
            g, j = [lam("y", app("a", pair("y", app("y", v)))) for v in (I, L)]
            t = two(I, app(omega, app("b", I)))
            control = app("a", pair(t, I))
            alt = app("a", pair(t, app(omega, eta("b"))))
            h = two(pair(control, "b"), pair(alt, eta("b")))
            w, v = [app("a", pair(h, pair(control, end))) for end in ("b", eta("b"))]
            premise = [app(outer, g), app(outer, j)]
            query = [app(w, *middle), app(v, *middle)]
            packed = [app(outer, g, w), app(outer, j, w), app(outer, j, v)]
            self.check_wrappers(xs, premise + query + packed, [0, 0, 0, 1, 0, 0, 1])
