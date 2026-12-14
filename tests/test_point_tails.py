"""Deterministic finite tests of the ordinary arguments C181–186."""
from __future__ import annotations

from collections import defaultdict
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


def pack(*xs):
    return lam(["sel"], app("sel", *xs))


def records(forward, backward, blocks, start, bound):
    v, suffix = start
    cells = (v,)
    for i in range(bound + 1):
        tape = cells
        for _ in range(bound + 1 - i):
            yield tape, suffix
            tape += (backward[tape[-1]],)
        v = forward[v]
        suffix = blocks[v] + suffix
        cells = (v,) + cells


def connected(edges, start):
    seen = set()
    pending = [start]
    while pending:
        u = pending.pop()
        if u not in seen:
            pending.extend(edges[u])
            seen.add(u)
    return seen


class Tails(unittest.TestCase):
    def test_changing_blocks(self):
        # Intersect restored tapes, independently compute the undirected
        # graph of *one* reversible move acting on ordinary argument lists.
        bound = 3
        for n in range(1, 4):
            states = range(n)
            words = [w for r in range(bound + 1) for w in product((0, 1), repeat=r)]
            inputs = list(product(states, words))
            for d in (1, 2):
                blocks = [tuple((v >> j) & 1 for j in range(d)) for v in states]
                for s, r in product(product(states, repeat=n), repeat=2):
                    graph, histories = defaultdict(set), defaultdict(set)
                    for x in inputs:
                        p, a = x
                        if r[s[p]] == p and len(a) + d <= bound:
                            y = s[p], blocks[s[p]] + a
                            graph[x].add(y)
                            graph[y].add(x)
                        for rec in records(s, r, blocks, x, bound):
                            histories[rec].add(x)
                    common = defaultdict(set)
                    for xs in histories.values():
                        for x in xs:
                            common[x].update(xs)
                    for x in inputs:
                        self.assertEqual(common[x], connected(graph, x))

    def test_projection_order(self):
        for k in range(1, 4):
            for p, q in product(product(range(2), repeat=k), repeat=2):
                for d in (1, 2):
                    for seq in product(range(k), repeat=3*d):
                        if any(p[j] != q[i] for i, j in zip(seq, seq[d:])):
                            continue
                        c = tuple(p[i] for i in reversed(seq[:d]))
                        b = tuple(q[i] for i in reversed(seq[-d:]))
                        left = b + tuple(p[i] for i in reversed(seq))
                        right = tuple(q[i] for i in reversed(seq)) + c
                        self.assertEqual(left, right)

    def test_finite_cap(self):
        x, y = widths._name(0), widths._name(1)
        local = ("bound0",)
        base = [x, y, ("lambda", local), ("lambda", ("app", x, local))]
        terms = base + [("app", h, arg) for h in (x, y) for arg in base]
        terms += [("app", a, b) for a in terms[4:] for b in terms]
        for t in terms:
            cap = widths._size(t) + 4
            for w in product((None, 0, 1, 3), repeat=2):
                finite = tuple(cap if i is None else i for i in w)
                for mode in (False, True):
                    self.assertEqual(widths._general(t, w, small=mode),
                                     widths._general(t, finite, small=mode))

    def test_token_order(self):
        for d in range(1, 5):
            for mask in product((True, False), repeat=d):
                state = lam(["t"], app("U", pack("b", "t")))
                tokens = []
                for i in range(3):
                    token = pack(*(f"x{i}_{j}" for j in range(d) if mask[j]))
                    state = lam(["t"], app(state, pack(token, "t")))
                    tokens.append(token)
                    expect = "t"
                    for field in reversed(tokens):
                        expect = pack(field, expect)
                    self.assertTrue(named.compare(app(state, "t"), app("U", pack("b", expect)), 100))
                    self.assertFalse(named.compare(expect, "t", 100))

    def test_actual_arity_two_codes(self):
        fz = app("f", "z")
        left, right = [lam("ab", app("b", lam("fz", app("a", *args))))
                       for args in [(fz, "f"), ("f", fz, fz)]]
        row = (named.K, I)
        deed = lam("p", app("p", *row, I))
        for term in (left, right):
            self.assertTrue(named.compare(app(named.code(term), deed), app(term, *row), 100))
        self.assertFalse(named.compare(app(named.code(left), deed), app(named.code(right), deed), 100))


if __name__ == "__main__":
    unittest.main()
