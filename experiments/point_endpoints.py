"""C170 and C172. Common original consequences at Simple solutions.

Use point_syntax.py de Bruijn syntax. Public comparisons are two neutral
bodies in one positive prefix, with the first prefix name as candidate.
Header parameters in a law are numbered 0 through s-1 in field order
(index 0 first). Positions of erased fields are also zero based.

No test for general encoded inclusion or individual recovery is intended.
"""
from __future__ import annotations

from functools import lru_cache
from itertools import product

import point_erasure as erasure
import point_syntax as syntax
import point_widths as widths


def _captures(t, count, depth=0):
    if t[0].startswith("bound"):
        return depth <= int(t[0][5:]) < depth + count
    return any(_captures(q, count, depth + (t[0] == "lambda")) for q in t[1:])


class TupleErasure:
    """Erase independent positions among m arbitrary independent fields."""

    def __init__(self, m, positions):
        self.positions = frozenset(positions)
        if (type(m) is not int or m < 1 or not self.positions
                or any(type(i) is not int or not 0 <= i < m for i in self.positions)):
            raise ValueError("Expected nonempty set of positions in a positive width")
        self.m = m
        # C103 alignment skipping all m fields at the root.
        body = 0
        for _ in range(m):
            body = (body, 1)
        self.alignment = erasure.Pattern((body,))

    def common(self, arity, pair):
        syntax._check_equations(arity, pair)
        node = f"head{arity-1}"

        def canonical(t):
            parts = tuple(canonical(q) for q in t[1:])
            if t[0] != node or self.alignment.path(parts[0]):
                return (t[0], *parts)
            child = parts[0]
            r, _, fields = erasure._parts(child)
            if any(_captures(q, r) for i, q in enumerate(fields[:self.m])
                   if i not in self.positions):
                return (node, child)
            visible = (("lambda", ("bound0",)) if i in self.positions else q
                       for i, q in enumerate(fields))
            child = widths._apply((f"bound{r-1}",), visible)
            for _ in range(r):
                child = ("lambda", child)
            return (node, child)

        p, q = (canonical(syntax.pad(t, {arity-1: 1})) for t in pair)
        return p == q


def _max_spine(t):
    _, _, args = widths._parts(t)
    return max([len(args), *(_max_spine(u) for u in args)])


def _bad_profile(left, right, size):
    bound = max(_max_spine(left), _max_spine(right)) + 1
    for b in product(range(bound + 1), repeat=size):
        if (not (widths._general(left, b) and widths._general(right, b))
                and widths._expand(left, b) != widths._expand(right, b)):
            return b
    return None


class Laws:
    """Finite list of pairs of extra neutral fields with the same header."""

    def __init__(self, size, laws):
        if type(size) is not int or size < 1:
            raise ValueError("Expected a positive number of header fields")
        self.size = size
        self.rules = []
        self.bad = None
        for i, pair in enumerate(laws):
            rule = widths._checked_tuple(size, pair, 2, neutral=True)
            if rule[0] == rule[1]:
                continue
            self.rules.append(rule)
            if self.bad is None:
                b = _bad_profile(*rule, size)
                if b is not None:
                    self.bad = (i, b)

    def common(self, arity, pair):
        """Do all closed Simple solutions satisfy this original comparison?"""
        syntax._check_equations(arity, pair)
        if self.bad is not None:
            return TupleErasure(self.size + 1, [self.size]).common(arity, pair)
        if not self.rules:
            return pair[0] == pair[1]
        node = f"head{arity-1}"

        def fields(t):
            r, head, args = erasure._parts(t)
            if (r, head, len(args)) != (1, 0, self.size + 1):
                return None
            # Compare under two fresh binders, exchanging the selector.
            if all(equal(syntax._shift(d, 1), syntax._shift(d, 1, 1)) for d in args):
                return args
            return None

        def walk(header, start, end):
            orders = tuple(map(widths._order, header))
            edges = []
            for left, right in self.rules:
                if widths._expand(left, orders) == widths._expand(right, orders):
                    continue
                edges.append(tuple(widths._normal(widths._instantiate(t, header))
                                   for t in (left, right)))
            pending = [start]
            while pending:
                p = pending.pop()
                if equal(p, end):
                    return True
                keep = []
                for a, b in edges:
                    if equal(p, a):
                        pending.append(b)
                    elif equal(p, b):
                        pending.append(a)
                    else:
                        keep.append((a, b))
                edges = keep
            return False

        @lru_cache(None)
        def equal(u, v):
            if u == v:
                return True
            if u[0] != v[0]:
                return False
            if all(equal(a, b) for a, b in zip(u[1:], v[1:], strict=True)):
                return True
            if u[0] != node:
                return False
            x, y = fields(u[1]), fields(v[1])
            if x is None or y is None or not all(
                    equal(a, b) for a, b in zip(x[:-1], y[:-1], strict=True)):
                return False
            return walk(x[:-1], x[-1], y[-1])

        return equal(*(syntax.pad(t, {arity-1: 1}) for t in pair))
