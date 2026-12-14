"""Independent finite checks for the C094 syntax test and C095 restriction."""
from __future__ import annotations

from functools import lru_cache
import importlib.util
from itertools import combinations_with_replacement, product
from pathlib import Path
import sys
import unittest

EXPERIMENTS = Path(__file__).resolve().parents[1] / "experiments"
sys.path.insert(0, str(EXPERIMENTS))
import point_syntax as syntax

_spec = importlib.util.spec_from_file_location("named", EXPERIMENTS / "open-inputs/check.py")
named = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(named)


def reference(t, lengths):
    """Simultaneous substitution with explicit named lambdas and beta reduction."""
    def subst(node, stack):
        if isinstance(node, int):
            if node < len(stack):
                return stack[node]
            i = node - len(stack)
            xs = [f"fresh{j}" for j in range(lengths.get(i, 0))]
            return named.lam(xs, named.app(f"h{i}", *xs))
        if len(node) == 1:
            x = f"x{len(stack)}"
            return named.lam([x], subst(node[0], (x, *stack)))
        return named.app(*(subst(v, stack) for v in node))

    p = subst(t, ())
    for _ in range(100):
        q = named.step(p)
        if q is None:
            return named.alpha(p)
        p = q
    raise AssertionError("inconclusive expansion")


def flatten(t):
    """Erase the node grouping, keeping the head name and de Bruijn indices."""
    op, *children = t
    if op.startswith("head"):
        return named.app("h" + op[4:], *map(flatten, children))
    if op.startswith("bound"):
        return int(op[5:])
    return tuple(map(flatten, children))


def closure(left, right, u, v):
    """Finite congruence closure on ungrouped trees by repeated saturation."""
    classes = {}

    def collect(t):
        if t in classes:
            return
        if isinstance(t, tuple):
            for x in t:
                collect(x)
        classes[t] = len(classes)

    def merge(i, j):
        for t in classes:
            if classes[t] == j:
                classes[t] = i

    for term in (left, right, u, v):
        collect(term)
    merge(classes[left], classes[right])
    while True:
        found = {}
        for t, value in classes.items():
            if isinstance(t, tuple):
                key = tuple(classes[x] for x in t)
                previous = found.setdefault(key, value)
                if previous != value:
                    merge(previous, value)
                    break
        else:
            return classes[u] == classes[v]


@lru_cache(None)
def terms(scope, size, *, root=False):
    if size == 1:
        return tuple(range(scope))
    out = [] if root else [(p,) for p in terms(scope + 1, size - 1)]
    for n in range(1, size - 1):
        out.extend(product(terms(scope, n, root=True), terms(scope, size - n - 1)))
    return tuple(out)


def reflexive(eq, lengths):
    return reference(eq[0], lengths) == reference(eq[1], lengths)


class PointSyntaxTests(unittest.TestCase):
    def test_promises(self):
        for arity, bad in [(0, 0), (2, -1), (2, 2), (2, ((0,), 1)),
                           (2, (0, (3,))), (2, (0,)), (2, (0, ((0,), 0)))]:
            with self.assertRaises(ValueError):
                syntax.follows(arity, (0, bad), (0, 0))

        for w in [{}, {0: 2}, {-1: 0}, {1: -1}, {2: 1}, {1: True}]:
            with self.assertRaises(ValueError):
                syntax.follows(2, ((0, 0), (1, 1)), (0, 1), widths=w)

    def test_expansion(self):
        for size in range(1, 7):
            for body in terms(2, size, root=True):
                for i, j in product(range(4), repeat=2):
                    widths = {0: i, 1: j}
                    self.assertEqual(flatten(syntax.pad(body, widths)), reference(body, widths))

    def test_congruence_and_dichotomy(self):
        names = [t for size in range(1, 5) for t in terms(2, size, root=True)]
        names += [(0, ((1, 0),)), (1, ((2, 0),)), ((1, 0), 1), (1, (1, 0))]
        pairs = list(combinations_with_replacement(names, 2))
        for a, b in product(pairs, repeat=2):
            w = syntax.profile(a)
            x, y, p, q = (reference(t, w) for t in (*a, *b))
            test = syntax.follows(2, a, b)
            self.assertEqual(test, closure(x, y, p, q), (a, b))
            if len(w) == 2:
                for h, n in w.items():
                    x0, y0, p0, q0 = (reference(t, {h: n}) for t in (*a, *b))
                    actual = syntax.follows(2, a, b, widths={h: n})
                    self.assertEqual(actual, closure(x0, y0, p0, q0))
                self.assertEqual(syntax.viable(2, a, b), a == b or a == b[::-1])
            if not test or not syntax.viable(2, a, b):
                continue
            z = syntax.profile(b)
            if x == y or reflexive(b, z):
                profile = w if x == y else z
                self.assertTrue(reflexive(a, profile) and reflexive(b, profile))
                for h, n in profile.items():
                    for j in range(n + 1):
                        self.assertEqual(reflexive(a, {h: j}), reflexive(b, {h: j}), (a, b, h, j))
            else:
                self.assertEqual(w, z)
                self.assertEqual({x, y}, {p, q})

    def test_minimum(self):
        widths = list(product(range(4), repeat=2))
        names = [t for size in range(1, 7) for t in terms(2, size, root=True)]
        values = {t: [reference(t, {0: i, 1: j}) for i, j in widths] for t in names}
        for a, b in combinations_with_replacement(names, 2):
            bound = syntax.minimum(2, (a, b))
            for (i, j), x, y in zip(widths, values[a], values[b]):
                expected = bound is not None and i >= bound.get(0, 0) and j >= bound.get(1, 0)
                self.assertEqual(x == y, expected, (a, b, bound, i, j))

        # The root profile by itself misses a change visible on expanding g.
        h = 1
        packed = (((0, 1), 2),)
        changed = (((0, ((2, 0),)), ((3, 0),)),)
        half = (((0, ((2, 0),)), 2),)
        a, b = ((h, packed), (h, changed)), ((h, packed), (h, half))
        self.assertTrue(syntax.compatible(2, a, b))
        self.assertEqual(syntax.minimum(2, a), {0: 1, 1: 1})
        self.assertEqual(syntax.minimum(2, b), {0: 1})
        self.assertFalse(syntax.viable(2, a, b))

    def test_cases(self):
        # h = h I entails h I = h I I. A rigid head is allowed.
        i, h, g = (0,), 1, 0
        e = (h, (h, i))
        f = ((h, i), ((h, i), i))
        self.assertTrue(syntax.follows(2, e, f))
        self.assertFalse(syntax.follows(2, f, e))
        # Distinct root letters and an additional common suffix.
        self.assertTrue(syntax.follows(2, ((h, i), g), (((h, i), g), (g, g))))
        # Each equation expands to the other at their common root profile.
        # Expanding g alone leaves a distinction, so they are inequivalent.
        x = ((h, h), (g, g))
        y = ((h, ((2, 0),)), (g, g))
        self.assertTrue(syntax.compatible(2, x, y))
        self.assertFalse(syntax.follows(2, x, y, widths={g: 1}))
        self.assertFalse(syntax.viable(2, x, y))
        # A lower-order assignment remains to be checked. At h=g=Ω,
        # the first pair is reflexive, the second fails by cancellation.
        eta = ((2, 0),)
        self.assertTrue(syntax.compatible(2, ((h, h), (h, h)), ((h, h), (h, eta))))
        self.assertFalse(syntax.viable(2, ((h, h), (h, h)), ((h, h), (h, eta))))
        # Two cross-implications can hold only because the conclusion
        # becomes reflexive in the premise's profile, and vice versa.
        swap = ((h, (g, g)), (h, (g, ((1, 0),))))
        other = ((g, (h, h)), (g, (h, eta)))
        self.assertTrue(syntax.compatible(2, swap, other))
        self.assertFalse(syntax.viable(2, swap, other))
        # Both become reflexive on expanding h despite distinct outer heads.
        a, b = (g, h), (g, eta)
        self.assertTrue(syntax.viable(2, ((h, a), (h, b)), (a, b)))
        # A common guard and one eta choice as in the C068 root pattern.
        u, v = (h, i), (h, (i,))
        base = ((g, u), (u, g))
        alt = ((g, v), (u, g))
        change = ((g, v), (u, ((1, 0),)))
        self.assertTrue(syntax.viable(2, (base, alt), (base, change)))


if __name__ == "__main__":
    unittest.main()
