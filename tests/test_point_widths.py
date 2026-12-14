"""Finite checks on the width procedure and an independent named reducer."""
from __future__ import annotations

from functools import lru_cache
import importlib.util
from itertools import product
from pathlib import Path
import sys
import unittest

EXPERIMENTS = Path(__file__).resolve().parents[1] / "experiments"
sys.path.insert(0, str(EXPERIMENTS))
import point_widths as widths

_spec = importlib.util.spec_from_file_location("named", EXPERIMENTS / "open-inputs/check.py")
named = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(named)
app, lam = named.app, named.lam
I, L = (0,), ((0,),)
System = widths.System


def eta(p, n):
    names = [f"eta{i}" for i in range(n)]
    return lam(names, app(p, *names))


def source(t, values, stack=()):
    if isinstance(t, int):
        return stack[t] if t < len(stack) else values[t-len(stack)]
    if len(t) == 1:
        x = f"b{len(stack)}"
        return lam([x], source(t[0], values, (x, *stack)))
    return app(*(source(q, values, stack) for q in t))


def render(t, values, stack=()):
    op = t[0]
    if op.startswith("head"):
        return values[int(op[4:])]
    if op.startswith("bound"):
        return stack[int(op[5:])]
    if op == "lambda":
        x = f"b{len(stack)}"
        return lam([x], render(t[1], values, (x, *stack)))
    assert op == "app"
    return app(render(t[1], values, stack), render(t[2], values, stack))


def nf(t, limit=150):
    for _ in range(limit):
        u = named.step(t)
        if u is None:
            return t
        t = u
    raise AssertionError("inconclusive reduction")


@lru_cache(None)
def trees(scope, size, neutral=True):
    if size == 1:
        return tuple(range(scope))
    out = [] if neutral else [(p,) for p in trees(scope + 1, size - 1, False)]
    for n in range(1, size - 1):
        out.extend(product(trees(scope, n), trees(scope, size-n-1, False)))
    return tuple(out)


def switch(ts, binder=False):
    left = 1 + int(binder)
    for t in ts:
        left = (left, t)
    pair = ((left, I), (left, L))
    return tuple((t,) for t in pair) if binder else pair


class WidthTests(unittest.TestCase):
    def test_promises(self):
        for bad in [[], [(1, ())], [(0, (0,))], [(1, (I,))], [(1, ((0, (2,)),))],
                    [(2, (0, (I, 1)))], [(1, (0,)), (1, (0, 0))]]:
            with self.assertRaises(ValueError):
                System(bad)
        s = System([(1, (0,))])
        for v in [(-1,), (), (True,), (1, 2)]:
            with self.assertRaises(ValueError):
                s.independent(v)
        with self.assertRaises(ValueError):
            s.forces(1, ((I, I),))
        with self.assertRaises(ValueError):
            s.common(1, (0, (2,)))

    def test_private_packets(self):
        # The letter in a marked argument can occur below a binder.
        for ts in [((0, I), (0, L)), ((0, 1), (1, 0)), (0, (0, (2,)))]:
            self.assertTrue(System([(2, ts)]).independent((0, 0)))
        self.assertFalse(System([(2, (0, (0, 1), 1))]).independent((0, 0, 0)))
        self.assertFalse(System([(1, (0, 0))]).independent((2, 2)))
        # Initial prefixes cannot give independent longer spines.
        s = System([(1, (0, (0, I), ((0, I), I)))])
        self.assertFalse(s.independent((1, 0, 0)))
        self.assertTrue(s.independent((1, 1, 0)))
        self.assertTrue(s.forces(2, (((1, 0),), 1, (1, I))))
        self.assertFalse(s.forces(2, (((1, 0),), 1, (1, L))))

    def test_order_and_deficit(self):
        # k (lambda z. x (k x I)) needs a residual binder at width two.
        ts = (0, 1, (0, ((2, ((1, 2), I)),)))
        s = System([(2, ts)])
        for r in range(4):
            for d in range(2):
                self.assertEqual(s.independent((r, 0, d)), r >= 2 and d >= 1)
        # Expanding y before k makes the two displayed arguments coincide.
        ts = (0, 1, (0, ((0, 2),)), (0, ((0, ((3, 0),)),)))
        s = System([(2, ts)])
        row = widths._advance(s.initial[0], {0: 1, 1: 1})
        self.assertLess(len(widths._free(row)), 4)
        self.assertTrue(s.independent((1, 1, 0, 0)))
        self.assertTrue(s.independent((1, 0, 0, 0)))
        self.assertFalse(s.independent((0, 1, 0, 0)))

    def test_generators_and_normal_targets(self):
        # D(x,x I) forces exactly p=x I or x exposing one binder.
        s = System([(1, (0, (0, I)))])
        sample = [(0, False), ((0, I), True), ((0, L), False), (I, False)]
        for p, ok in sample:
            self.assertEqual(s.forces(1, (0, p)), ok)
            self.assertTrue(s.forces(1, (I, p)))
            self.assertEqual(s.common(2, switch((0, p))), ok)
            self.assertTrue(s.common(2, switch((I, p))))
        # Two premise tuples denote a union of tests.
        both = System([(1, (0, (0, I))), (2, (1, (1, L)))])
        self.assertTrue(both.forces(1, (0, (0, L))))
        self.assertFalse(both.forces(1, (0, (0, (0, L)))))
        # The second identity is tested under a binder.
        self.assertTrue(both.common(2, switch((0, (0, L)), binder=True)))
        self.assertFalse(both.common(2, switch((1, (1, 0)), binder=True)))

    def test_nested_nodes(self):
        s = System([(1, (0, (0, I)))])
        u, v = switch((0, (0, I)))
        self.assertTrue(s.common(2, ((u, I), (v, I))))
        self.assertFalse(s.common(2, ((u, I), (v, L))))
        # A partial candidate has lambda order at least one.
        self.assertTrue(s.common(2, switch((1, u))))
        # An overapplied node is rigid and its argument remains visible.
        self.assertTrue(s.common(2, switch((u, (v, I)))))
        self.assertFalse(s.common(2, switch((u, (v, L)))))
        self.assertTrue(s.common(2, (1, ((2, 0),))))

    def test_named_specialization(self):
        # Each transition must preserve the old assignments at the
        # raised widths. Use named substitution and actual beta reduction.
        for n in range(1, 7):
            for t in trees(2, n):
                s = System([(2, (0, 1, t))])
                initial = s.initial[0]
                for i, j in product(range(3), range(2)):
                    row = widths._advance(initial, {0: i, 1: j})
                    args = [eta("f", i), eta("g", j)]
                    val = nf(source(t, args))
                    args.append(val)
                    for k, expr in enumerate(row):
                        if type(expr) is int:
                            self.assertEqual(named.compare(eta(args[k], expr), args[k], 150), True)
                        else:
                            self.assertTrue(widths._general(expr, widths._free(row)))
                            self.assertEqual(named.compare(render(expr, args), args[k], 150), True)

    def test_probe_against_typing(self):
        # Use small concrete probes. The named reducer sees no width labels.
        def selected(t):
            if isinstance(t, str):
                return False
            if len(t) == 3:
                return selected(t[2])
            op, arg = t
            if op == "v":
                local = []
                head = arg
                while isinstance(head, tuple) and len(head) == 3:
                    local.append(head[1])
                    head = head[2]
                while isinstance(head, tuple):
                    head = head[0]
                if head in local:
                    return True
            return selected(op) or selected(arg)

        t0 = lam("abcd", named.I)
        p = lam("de", app("c", "d", "e", app("v", "d"), app("v", "e"),
                            app("d", t0, t0), app("e", t0, t0)))
        k = lam("z", app("q", "z", app("z", p, p)))
        names = ("k", "y")
        for child in ("k", "y", named.I, app("k", "y"), app("k", named.I),
                      app("y", named.I), lam("x", app("y", "x")),
                      lam("x", app("y", app("x", named.I))),
                      lam("x", app("y", app("x", "y")))):
            term = app("k", child)
            value = nf(named.subst(term, "k", k))
            raw = widths.syntax.pad(named.alpha(term, names), {})
            self.assertEqual(selected(value),
                             not widths._general(raw, {0: 1, 1: 0}), msg=child)


if __name__ == "__main__":
    unittest.main()
