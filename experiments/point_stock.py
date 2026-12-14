"""Decide finite normal constraints with rigid readings (C136).

Use de Bruijn indices, singleton tuples for lambda and pairs for
application. After subtracting binder depth the first k indices are
stock, any remaining indices are ordinary free names. In a basis,
's0', ... denote stock, 'x0', ... denote free names and local indices
remain integers. A basis stands for a closed rigid assignment by C136.
"""

from __future__ import annotations

from dataclasses import dataclass
from functools import lru_cache
from itertools import combinations


def _stock(t):
    return isinstance(t, str) and t.startswith("s")


def _parse(t, k, depth=0, row=False):
    if type(t) is int and t >= 0:
        if t < depth:
            return t
        i = t - depth
        if i < k:
            return f"s{i}"
        if not row:
            return f"x{i - k}"
    if isinstance(t, tuple) and len(t) == 1:
        return (_parse(t[0], k, depth + 1, row),)
    if isinstance(t, tuple) and len(t) == 2:
        p, q = (_parse(x, k, depth, row) for x in t)
        if _kind(p) != 1:
            return p, q
    raise ValueError("expected a scoped normal term")


def _kind(t):
    return len(t) if isinstance(t, tuple) else 0


def _support(t, depth=0):
    if type(t) is int:
        return set() if t < depth else {t - depth}
    if isinstance(t, str):
        return set() if _stock(t) else {t}
    return set().union(*(_support(x, depth + (len(t) == 1)) for x in t))


@dataclass
class Basis:
    aliases: dict
    rules: dict

    def normal(self, term):
        def reduce(t):
            if not isinstance(t, tuple):
                return self.aliases.get(t, t)
            node = tuple(reduce(x) for x in t)
            return self.rules.get(node, node)

        return reduce(_parse(term, len(self.aliases)))

    def equal(self, left, right):
        return self.normal(left) == self.normal(right)


def basis(k, equations=(), inequations=()):
    """Return a basis satisfying all constraints, or None if inconsistent."""
    if type(k) is not int or k < 0:
        raise ValueError("expected a nonnegative stock size")
    symbols = [f"s{i}" for i in range(k)]
    parent = {s: s for s in symbols}

    def visit(t):
        if t not in parent:
            if isinstance(t, tuple):
                for x in t:
                    visit(x)
            parent[t] = t
        return t

    def root(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    def union(x, y):
        i, j = root(x), root(y)
        if i == j:
            return False
        parent[i] = j
        return True

    for left, right in equations:
        union(visit(_parse(left, k)), visit(_parse(right, k)))
    negatives = list(inequations)
    for left, right in negatives:
        _parse(left, k)
        _parse(right, k)

    supports = {t: _support(t) for t in parent}
    changed = True
    while changed:
        changed = False
        for x, y in combinations(parent, 2):
            if root(x) == root(y):
                if supports[x] != supports[y]:
                    return None
                if _stock(x) or _stock(y):
                    other = y if _stock(x) else x
                    if not _stock(other) and _kind(other) != 2:
                        return None
                elif not _kind(x) or _kind(x) != _kind(y):
                    return None  # distinct leaves, or incompatible roots
                else:
                    for a, b in zip(x, y):
                        changed |= union(a, b)
            elif _kind(x) and _kind(x) == _kind(y):
                if all(root(a) == root(b) for a, b in zip(x, y)):
                    changed |= union(x, y)

    owners = {}
    for s in symbols:
        owners.setdefault(root(s), s)

    @lru_cache(maxsize=None)
    def rep(c):
        if c in owners:
            return owners[c]
        if isinstance(c, tuple):
            return tuple(rep(root(x)) for x in c)
        return c

    aliases = {s: rep(root(s)) for s in symbols}
    rules = {}
    for t in parent:
        if _kind(t) == 2 and root(t) in owners:
            rules[tuple(rep(root(x)) for x in t)] = rep(root(t))
    result = Basis(aliases, rules)
    return None if any(result.equal(x, y) for x, y in negatives) else result


def row_basis(arity, equations=(), inequations=()):
    """Require exact positive common arity and no other free names."""
    if type(arity) is not int or arity <= 0:
        raise ValueError("expected positive common arity")
    pos, neg = list(equations), list(inequations)
    for x, y in pos + neg:
        for term in (x, y):
            if _kind(term) == 1:
                raise ValueError("expected neutral body at the indicated arity")
            _parse(term, arity, row=True)
    return basis(arity, pos, neg)
