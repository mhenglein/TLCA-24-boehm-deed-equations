"""Finite checks for C173–C180, with the independent named reducer."""
from __future__ import annotations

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
app, lam, I = named.app, named.lam, named.I


def tapes(s, r, x, n):
    # Data in every history of at most n slots, omitting the repeated
    # last vertex stored at the rear command.
    result = set()
    front = [x]
    for i in range(n):
        path = front.copy()
        for _ in range(n-i):
            result.add(tuple(path))
            path.append(r[path[-1]])
        front = [s[front[0]], *front]
    return result


def pack(fields):
    return lam(["sel"], app("sel", *fields))


def same(left, right):
    result = named.compare(left, right, 300)
    if result is None:
        raise AssertionError("inconclusive named beta calculation")
    return result


def record(t, dead):
    w = max(dead) + 1
    positions = [f"u{i}" for i in range(w)]
    k = lam(positions, app("k", pack([v for i, v in enumerate(positions) if i not in dead])))
    return lam("k", app(t, k))


def restored(b, dead):
    w = max(dead) + 1
    slots = [I if i in dead else f"x{i}" for i in range(w)]
    inside = lam([v for v in slots if v != I], app("j", *slots))
    return lam("j", app(b, lam("d", app("d", inside))))


def direct(t, dead, value):
    w = max(dead) + 1
    fields = [f"u{i}" for i in range(w)]
    k = lam(fields, app("j", *(value if i in dead else u for i, u in enumerate(fields))))
    return lam("j", app(t, k))


def observe(t, s, masks, r=4, n=8, *, override=None):
    # Literal C180 count dispatcher. Slots are numbered from zero.
    data = [f"slot{i}" for i in range(n)]
    e = lam([*data, "handler"], app("handler", s, *data))
    handlers = []
    for i in range(n+1):
        d = n-i
        m = d-r+1
        spare = [f"rest{j}" for j in range(d)]
        if override is not None:
            result = override(t) if m == 2 else lam("v", I)
        elif m in masks:
            live = pack([u for j, u in enumerate(data[:m]) if j not in masks[m]])
            result = pack([f"tag{m}", live])
        else:
            result = app("B", "input")
        handlers.append(lam(["input", *data, *spare], result))
    return app(t, e, *([app("B", s)] * (r-1)), *handlers)


class Turns(unittest.TestCase):
    def test_graph_against_tapes(self):
        for n in range(1, 4):
            states = range(n)
            for s, r in product(product(states, repeat=n), repeat=2):
                connected = {(x, x) for x in states}
                for x in states:
                    if r[s[x]] == x:
                        connected.update([(x, s[x]), (s[x], x)])
                for v in states:
                    connected |= {(x, y) for x, y in product(states, repeat=2)
                                  if (x, v) in connected and (v, y) in connected}
                traces = [tapes(s, r, x, n) for x in states]
                seen = {(x, y) for x, y in product(states, repeat=2) if traces[x] & traces[y]}
                self.assertEqual(seen, connected)

    def test_separate_projections(self):
        u, v = "u", "v"
        for x, y in [(u, v), (I, u), (I, I), (app(u, v), lam("z", app("z", v)))]:
            left = pack([x, y, app(x, y), app(x, y, y)])
            right = pack([y, x, app(x, y, y), app(x, y)])

            def turn(t):
                first, second = [app(t, lam("abcd", z)) for z in "ab"]
                return pack([second, first, app(first, second, second), app(first, second)])

            self.assertTrue(same(turn(left), right))
            x1, y1 = [app(right, lam("abcd", z)) for z in "ba"]
            self.assertTrue(same(pack([x1, y1, app(x1, y1), app(x1, y1, y1)]), left))
        # A forward hit alone does not establish a reversible step.
        self.assertTrue(same(turn(pack([u, v, I, I])), turn(pack([u, v, v, u]))))

    def test_composition(self):
        x, y = widths._name(0), widths._name(1)
        operand = ("lambda", ("bound0",))
        terms = [x, y, operand, ("app", x, y), ("app", y, operand),
                 ("app", ("app", x, x), y), ("lambda", ("app", x, ("bound0",)))]
        for b in product(range(3), repeat=2):
            for p in terms:
                k, h, args = widths._parts(p)
                if k or not widths._general(p, b):
                    continue
                deficit = max(0, b[widths._index(h)] - len(args))
                for order in (deficit, deficit + 1):
                    for q, small in product(terms, (True, False)):
                        if widths._general(q, (order, b[1]), small=small):
                            v = widths._instantiate(q, (p, y))
                            self.assertTrue(widths._general(v, b, small=small))

    def test_restore(self):
        for m in range(1, 5):
            data = [f"a{i}" for i in range(m)]
            for flags in product((True, False), repeat=m):
                dead = {j for j, flag in enumerate(flags) if flag}
                if not dead:
                    continue
                expected = pack([I if i in dead else x for i, x in enumerate(data)])
                self.assertTrue(same(restored(record(pack(data), dead), dead), expected))
                for t in ("t", I, lam("j", app("j", "j", "p"))):
                    self.assertTrue(same(restored(record(t, dead), dead), direct(t, dead, I)))

    def test_counts_and_captures(self):
        masks = {2: {1}, 4: {0, 2}}
        for m, r in product((1, 2, 3, 4), (1, 2, 3)):
            fields = [f"f{i}" for i in range(m)]
            extra = [f"e{i}" for i in range(r-1)]
            args = [lam(["w"], app(x, "w")) for x in extra]
            t = lam(["q", *extra], app("q", *fields, *args))
            if m in masks:
                kept = [x for i, x in enumerate(fields) if i not in masks[m]]
                expected = pack([f"tag{m}", pack(kept)])
            else:
                expected = app("B", "p")
            self.assertTrue(same(observe(t, "p", masks), expected))
            if m == 2:
                for head in ["q", *extra]:
                    bad = lam(["q", *extra], app("q", head, I, *args))
                    self.assertFalse(same(observe(bad, "p", masks), observe(bad, "v", masks)))

    def test_reference_dispatch(self):
        masks = {2: {1}, 4: {0, 2}}
        for length in (2, 4):
            t = pack([f"q{i}" for i in range(length)])
            selected = observe(t, "p", masks, override=lambda q: app("trial", q))
            target = app("trial", t) if length == 2 else lam("v", I)
            self.assertTrue(same(selected, target))
            self.assertTrue(same(app(selected, app("B", t)), app(target, app("B", t))))
            # The wrong-head trial drops the final input at both lengths.
            def trial(t, x):
                return app(t, lam([f"b{i}" for i in range(8)], I),
                           *([app("B", I)] * 3), app("B", x))
            self.assertTrue(same(trial(t, "p"), trial(t, "v")))
            for bad in ["q", lam("xy", app("y", "x"))]:
                self.assertFalse(same(trial(bad, "p"), trial(bad, "v")))


if __name__ == "__main__":
    unittest.main()
