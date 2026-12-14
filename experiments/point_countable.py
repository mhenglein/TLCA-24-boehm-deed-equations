"""Translate normal comparisons into the fixed binary queries of C121.

Use the de Bruijn syntax of point_syntax. The code denotes a system
of the supplied positive width. No execution of its enumerator is needed.
"""

from __future__ import annotations

import point_syntax as syntax

I = (0,)


def numeral(i):
    """Three-binder Scott numeral with a last sender, as in Recursors.lean."""
    if type(i) is not int or i < 0:
        raise ValueError("Expected a natural index")
    n = ((((0, 2),),),)
    for _ in range(i):
        n = ((((0, ((1, n), I)),),),)
    return n


def translate(code, width, arity, pair):
    """Return two neutral bodies for closure under the given common prefix."""
    if type(arity) is not int or arity < 1 or type(width) is not int or width < 1:
        raise ValueError("Expected positive arity and width")
    if not isinstance(pair, tuple) or len(pair) != 2:
        raise ValueError("Expected two bodies")
    n = numeral(code)
    first = arity - 1
    node = f"head{first}"

    def emit(t, depth=0):
        h, *args = t
        if h == node:
            data = (0, n)
            for u in args[:-1]:
                # Build each old field in its old scope, then pass one binder.
                data = data, lift(emit(u, depth))
            return ((first + depth, (data,)), emit(args[-1], depth))
        if h == "lambda":
            return (emit(args[0], depth + 1),)
        if h == "app":
            return emit(args[0], depth), emit(args[1], depth)
        if h.startswith("bound"):
            return int(h[5:])
        return depth + int(h[4:])

    def lift(t, local=0):
        if isinstance(t, int):
            return t if t < local else t + 1
        if len(t) == 1:
            return (lift(t[0], local + 1),)
        return lift(t[0], local), lift(t[1], local)

    for t in pair:
        syntax._check(t, arity)
    return tuple(((first, emit(syntax.pad(t, {first: width + 1}))), I) for t in pair)


def _index(t):
    """Parse a literal numeral in padded display syntax."""
    ident = ("lambda", ("bound0",))
    i = 0
    while True:
        for _ in range(3):
            if t[0] != "lambda":
                return None
            t = t[1]
        if t[0] != "app" or t[1] != ("bound0",):
            return None
        u = t[2]
        if u == ("bound2",):
            return i
        if (u[0] != "app" or u[2] != ident or u[1][0] != "app"
                or u[1][1] != ("bound1",)):
            return None
        i += 1
        t = u[1][2]


def requirements(arity, pair):
    """C122 only. Return a finite set required in W, or None for constant false."""
    if type(arity) is not int or arity < 1 or not isinstance(pair, tuple) or len(pair) != 2:
        raise ValueError("Expected a positive arity and two bodies")
    first = arity - 1
    node = f"head{first}"
    ident = ("lambda", ("bound0",))
    other = ("lambda", ident)
    wanted = set()

    def guard(p, q):
        if p[0] == "lambda":
            return True
        if q[0] != "app":
            return False
        i = _index(q[2])
        if i is None:
            return False
        if i:
            wanted.add(i - 1)
        return equal(p, q[1])

    def equal(u, v):
        if u[0] != v[0]:
            return False
        if u[0] == node and (u[3], v[3]) in ((ident, other), (other, ident)):
            return equal(u[1], v[1]) and equal(u[2], v[2]) and guard(u[1], u[2])
        return all(equal(s, t) for s, t in zip(u[1:], v[1:], strict=True))

    for t in pair:
        syntax._check(t, arity)
    return frozenset(wanted) if equal(*(syntax.pad(t, {first: 3}) for t in pair)) else None


def realize(arity, indices):
    """C122. Build the two wholly clean bodies, with None denoting false."""
    if type(arity) is not int or arity < 1:
        raise ValueError("Expected a positive arity")
    first = arity - 1
    if indices is None:
        return (first, I), (first, (I,))
    entries = list(indices)
    if any(type(i) is not int or i < 0 for i in entries):
        raise ValueError("Expected natural indices")

    def side(t):
        body = 0
        for j in entries:
            # Two intervening binders, for the tuple selector and x.
            arg = (((first + 2, 0), (0, numeral(j+1))), t)
            body = body, (arg,)
        return first, (body,)

    return side(I), side((I,))
