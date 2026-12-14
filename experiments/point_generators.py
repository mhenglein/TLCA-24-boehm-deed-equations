"""Open comparison procedures from C142 and C144 for finite public lists.

Use the de Bruijn syntax and exact arities of point_syntax. A None list
selects the ternary reader. Any finite iterable selects the binary reader.
Neither procedure simulates an unbounded stream or tests beta conversion.
"""

from functools import lru_cache

import point_syntax as syntax

I = ("lambda", ("bound0",))
L = ("lambda", I)


def _avoids(t, node, count=None, depth=0):
    """Avoid all external names, or only the indicated adjacent binders."""
    op, *children = t
    if op.startswith("bound"):
        i = int(op[5:]) - depth
        return i < 0 or (count is not None and i >= count)
    if op.startswith("head") and op != node:
        return count is not None
    return all(_avoids(u, node, count, depth + (op == "lambda")) for u in children)


def _column(t, node):
    depth = 0
    while t[0] == "lambda":
        t = t[1]
        depth += 1
    if depth and t[:2] == ("app", ("bound0",)) and _avoids(t[2], node, depth):
        return depth - 1
    return None


def original(arity, pair, *, public=None):
    """Decide the original bit at the relevant family of candidates."""
    syntax._check_equations(arity, pair)
    first = arity - 1
    node = f"head{first}"
    width = 3 if public is None else 2
    if public is not None:
        public = frozenset(public)
        if any(type(i) is not int or i < 0 for i in public):
            raise ValueError("expected natural column indices")

    @lru_cache(None)
    def equal(u, v):
        if u[0] != v[0]:
            return False
        if u[0] != node:
            return all(equal(a, b) for a, b in zip(u[1:], v[1:], strict=True))
        if not all(equal(a, b) for a, b in zip(u[1:-1], v[1:-1], strict=True)):
            return False
        if equal(u[-1], v[-1]):
            return True
        if (u[-1], v[-1]) not in ((I, L), (L, I)):
            return False
        p = u[1]
        if public is not None:
            return _avoids(p, node) or _column(p, node) in public
        q = u[2]
        return p[0] == "lambda" or (q[0] == "app" and equal(p, q[1])
                                    and _avoids(q[2], node))

    return equal(*(syntax.pad(t, {first: width}) for t in pair))
