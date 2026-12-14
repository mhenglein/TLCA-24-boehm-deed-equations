"""C166–C172. Independent named reductions and finite structural checks."""
from __future__ import annotations

import importlib.util
from itertools import product
from pathlib import Path
import sys
import unittest

EXPERIMENTS = Path(__file__).resolve().parents[1] / "experiments"
sys.path.insert(0, str(EXPERIMENTS))
import point_endpoints as tests
import point_syntax as syntax
import point_widths as widths

_spec = importlib.util.spec_from_file_location("named", EXPERIMENTS / "open-inputs/check.py")
named = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(named)
app, lam, I = named.app, named.lam, named.I
L = lam("w", I)


def eta(u, n=1):
    fresh = [f"x{i}" for i in range(n)]
    return lam(fresh, app(u, *fresh))


def node(*args):
    return app("a", lam("j", app("j", *args)))


def pair(u, v):
    # Closed terms after adding exactly the two prefix binders a,b.
    return tuple(named.alpha(t, ("b", "a")) for t in (u, v))


def rule(*args):
    return tuple(named.alpha(t, ("k", "y")) for t in args)


def general(t, context, small=False):
    # Direct named formulation of the C115 rules. Infinity is general only.
    env = context.copy()
    while isinstance(t, tuple) and len(t) == 3:
        env[t[1]] = float("inf") if small else 0
        t = t[2]
    operands = []
    while isinstance(t, tuple):
        t, child = t
        operands.insert(0, child)
    return ((not small or len(operands) >= env[t])
            and all(general(x, env, j < env[t]) for j, x in enumerate(operands)))


def capture(t, s, m, kept, r):
    # Direct C172 selector test with a free symbol for the injective box.
    def box(v):
        return app("B", v)

    def pack(*fields):
        return box(lam("j", app("j", *fields)))

    names = [f"d{i}" for i in range(m+r-1)]
    e = lam([*names, "c"], box(app("c", pack(*(names[i] for i in kept)), pack(*names, s))))
    return app(t, e, *([box(s)] * (r-1)), lam("uv", box("u")))


class Endpoints(unittest.TestCase):
    def test_promises(self):
        for size, laws in [(0, []), (True, []), (1, [(0, 1)]), (1, [(0, (0,))]),
                           (1, [((0, ((0,), 0)), 0)]), (1, [(0,)])]:
            with self.assertRaises(ValueError):
                tests.Laws(size, laws)
        for w in ([], [True], [2], [-1]):
            with self.assertRaises(ValueError):
                tests.TupleErasure(2, w)
        with self.assertRaises(ValueError):
            tests.Laws(1, []).common(2, ((0,), 1))

    def test_expansion_and_truncation(self):
        operands = ["y", eta("y"), I, L, "k", app("k", "y"),
                    lam("u", app("u", "y")), lam("u", app("y", "u", "u"))]
        ts = ["k", "y", *(app("k", u) for u in operands), app("k", I, I)]
        profiles = list(product(range(5), repeat=2))
        readings = {}
        for i, t in enumerate(ts):
            u = syntax.pad(rule(t)[0], {})
            for b in profiles:
                env = dict(zip(("k", "y"), b))
                expanded = t
                for letter, width in env.items():
                    expanded = named.subst(expanded, letter, eta(letter, width))
                for _ in range(100):
                    step = named.step(expanded)
                    if step is None:
                        break
                    expanded = step
                else:
                    self.fail("inconclusive named expansion")
                v = syntax.pad(rule(expanded)[0], {})
                self.assertEqual(v, widths._expand(u, b))
                for small in (True, False):
                    self.assertEqual(general(t, env, small), general(expanded, env, small))
                    self.assertEqual(general(t, env, small), widths._general(u, b, small=small))
                readings[i, b] = (named.alpha(expanded), general(t, env))
        for i, j in product(range(len(ts)), repeat=2):
            def bad(b):
                x, gx = readings[i, b]
                y, gy = readings[j, b]
                return x != y and not (gx and gy)
            witness = tests.Laws(2, [rule(ts[i], ts[j])]).bad
            self.assertEqual(witness is not None, any(map(bad, profiles)))
            if witness is not None:
                self.assertTrue(bad(witness[1]))

    def test_second_raise(self):
        k, ki, kii = (syntax.pad(t, {}) for t in rule("k", app("k", I), app("k", I, I)))
        first = widths._advance(widths._initial((k, ki, kii)), {0: 1})
        self.assertEqual(widths._free(first), {0: 1, 1: 0})
        self.assertEqual(first[2], ("app", ("head1",), syntax.pad((0,), {})))
        self.assertEqual(widths._advance(first, {0: 8, 1: 8}), (8, 8, 7))

    def test_reinitialization(self):
        # Once direct p=h I disappears, the packet f p needs width 2.
        f, r, p = map(widths._name, range(3))
        terms = (f, r, ("app", f, p), ("app", ("app", f, p), r))
        cores = tuple(widths._expand(t, (3, 0, 0), core=True) for t in terms)
        self.assertEqual(widths._initial(cores), (0, 0, 0, ("app", p, r)))
        self.assertTrue(widths._general(("app", p, r), (3, 0, 2)))
        x = eta("a", 2)
        self.assertIs(named.compare(eta(app(x, "b")), app(x, "b"), 20), True)
        self.assertIs(named.compare(eta(app("a", "b")), app("a", "b"), 20), False)

    def test_decision(self):
        k, y = "k", "y"
        op = tests.Laws(2, [rule(app(k, y), app(k, eta(y)))])
        self.assertIsNone(op.bad)
        self.assertTrue(op.common(2, pair(node(I, "b", "b"), node(I, "b", eta("b")))))
        self.assertFalse(op.common(2, pair(node(I, "b", "b"), node(I, "b", I))))
        path = tests.Laws(3, [(0, 1), (2, 1)])
        p, q = node("b", I, L, "b"), node("b", I, L, L)
        self.assertTrue(path.common(2, pair(p, q)))
        self.assertFalse(path.common(2, pair(p, node("b", I, L, "j"))))
        self.assertTrue(path.common(2, pair(node(p, I, q, p), node(q, I, q, q))))
        bare = pair(app("b", "a"), app("b", eta("a")))
        self.assertTrue(path.common(2, bare))
        self.assertFalse(tests.Laws(1, [(0, 0)]).common(2, bare))

    def test_erasure_and_nested_capture(self):
        op = tests.Laws(1, [rule(app("k", I), app("k", L))])
        self.assertEqual(op.bad, (0, (1,)))
        self.assertTrue(op.common(2, pair(node("b", I), node("b", L))))
        self.assertFalse(op.common(2, pair(node("j", I), node("j", L))))
        for header, expected in [("b", True), ("k", False), ("w", False),
                                 (node("b", "k"), True), (node("k", "b"), False)]:
            def value(payload):
                return app("a", lam("kw", app("k", header, payload, eta("w"))))
            self.assertEqual(op.common(2, pair(value(I), value(L))), expected)
        erase = tests.TupleErasure(3, [0, 2])
        self.assertTrue(erase.common(2, pair(node("j", I, L), node(I, I, "j"))))
        self.assertFalse(erase.common(2, pair(node(I, "j", L), node(I, "j", I))))
        self.assertFalse(erase.common(2, pair(node(I, I, L), node(I, L, L))))

    def test_named_capture(self):
        for header in ["x", "k", "w", app("k", "x", I), lam("u", app("u", "w"))]:
            t = lam("kw", app("k", I, header, "p", eta("w")))
            first, second = [capture(t, s, 3, [1], 6) for s in ["a", "b"]]
            self.assertIs(named.compare(first, second, 160), header == "x")
            other = named.subst(t, "p", "q")
            self.assertIs(named.compare(first, capture(other, "a", 3, [1], 6), 160), True)

    def test_depth_increase(self):
        # A G computation takes fields of depth one to a display of depth two.
        value = app(lam("x", app("N", "x")), app("N", I))
        self.assertEqual(named.step(value), app("N", app("N", I)))
        self.assertTrue(general(app("k", "y"), {"k": 1, "y": 0}))


if __name__ == "__main__":
    unittest.main()
