"""Finite consequences of neutral parameter substitutions and switch laws.

External syntax as in point_syntax.py. A system consists of nonempty
tuples of the same positive length m, each with its own scope.
Every entry must be neutral and beta-normal. Indices in the source
scope denote parameters only. Slots of a tuple are numbered from zero
in tuple order. Further normal equations use their own scope, with
the first prefix variable as candidate.

This is the restricted decision procedure of C117 and C118. It does
not decide Point or equivalence of general encoded equations.
"""
from __future__ import annotations

from itertools import product

import point_syntax as syntax


def _name(i):
    return (f"head{i}",)


def _index(h):
    return int(h[0][4:])


def _apply(t, args):
    for arg in args:
        t = ("app", t, arg)
    return t


def _parts(t):
    n = 0
    while t[0] == "lambda":
        n += 1
        t = t[1]
    args = []
    while t[0] == "app":
        args.append(t[2])
        t = t[1]
    return n, t, args[::-1]


def _order(t):
    return _parts(t)[0]


def _wrap(count, t):
    missing = [(f"bound{i}",) for i in reversed(range(count))]
    t = _apply(syntax._shift(t, count), missing)
    for _ in missing:
        t = ("lambda", t)
    return t


def _expand(t, widths, *, core=False):
    """Expand free names. A core omits only the padding at the root."""
    if t[0] == "lambda":
        return ("lambda", _expand(t[1], widths))
    _, head, args = _parts(t)
    out = _apply(head, (_expand(x, widths) for x in args))
    if core or head[0].startswith("bound"):
        return out
    return _wrap(max(widths[_index(head)] - len(args), 0), out)


def _general(t, widths, locals_=(), *, small=False):
    """Structural G test. A None bound in locals_ means general only."""
    n, h, args = _parts(t)
    inside = ((None if small else 0),) * n + locals_
    width = inside[int(h[0][5:])] if h[0].startswith("bound") else widths[_index(h)]
    if small and (width is None or len(args) < width):
        return False
    return all(_general(arg, widths, inside, small=width is None or j < width)
               for j, arg in enumerate(args))


def _size(t):
    return 1 + sum(_size(x) for x in t[1:])


def _cut(t, packets):
    # All packets are closed in local indices, even under other binders.
    if t in packets:
        return (f"cut{packets[t]}",)
    return (t[0], *(_cut(x, packets) for x in t[1:]))


def _external(t):
    return t[0].startswith("head") or any(_external(x) for x in t[1:])


def _rename_cuts(t):
    if t[0].startswith("cut"):
        return _name(int(t[0][3:]))
    return (t[0], *(_rename_cuts(x) for x in t[1:]))


# A description has a natural width at each free slot. Each other
# entry is a neutral tree on just the free slots.
def _initial(terms):
    packets = {}
    slots = [None] * len(terms)
    for i in sorted(range(len(terms)), key=lambda j: _size(terms[j])):
        t = terms[i]
        v = _cut(t, packets)
        if _external(v):
            slots[i] = 0
            packets[t] = i
        else:
            slots[i] = _rename_cuts(v)
    return tuple(slots)


def _advance(desc, widths):
    """Raise the free widths and replace each new independent packet."""
    slots = list(desc)
    for i, w in widths.items():
        slots[i] = w
    widths = dict(widths)
    cores = {i: _expand(t, widths, core=True) for i, t in enumerate(desc)
             if not isinstance(t, int)}
    packets = {}
    for i in sorted(cores, key=lambda j: _size(cores[j])):
        t = cores[i]
        cut = _rename_cuts(_cut(t, packets))
        if _general(cut, widths):
            slots[i] = cut
        else:
            _, head, args = _parts(t)
            slots[i] = widths[i] = max(0, widths[_index(head)] - len(args))
            packets[t] = i
    return tuple(slots)


def _free(desc):
    return {i: w for i, w in enumerate(desc) if isinstance(w, int)}


def descriptions(initial, limits):
    """Enumerate descriptions within limits, branching over all width raises."""
    pending = list(initial)
    seen = set()
    while pending:
        row = pending.pop()
        if row in seen:
            continue
        seen.add(row)
        free = _free(row)
        if any(w > limits[i] for i, w in free.items()):
            continue
        yield row
        ranges = [range(w, limits[i] + 1) for i, w in free.items()]
        for ws in product(*ranges):
            if ws != tuple(free.values()):
                pending.append(_advance(row, dict(zip(free, ws))))


def _contract(t, arg, depth=0):
    if t[0].startswith("bound"):
        i = int(t[0][5:])
        if i == depth:
            return syntax._shift(arg, depth)
        return (f"bound{i-1}",) if i > depth else t
    return (t[0], *(_contract(x, arg, depth + (t[0] == "lambda")) for x in t[1:]))


def _normal(t):
    # Invoked only on typed expressions instantiated at the matched orders.
    if t[0] == "app":
        f, arg = _normal(t[1]), _normal(t[2])
        if f[0] == "lambda":
            return _normal(_contract(f[1], arg))
        return ("app", f, arg)
    return (t[0], *(_normal(x) for x in t[1:]))


def _instantiate(t, values, depth=0):
    if t[0].startswith("head"):
        return syntax._shift(values[_index(t)], depth)
    return (t[0], *(_instantiate(x, values, depth + (t[0] == "lambda")) for x in t[1:]))


def _fits(initial, values, equal):
    orders = tuple(map(_order, values))
    for row in descriptions(initial, orders):
        if all(w == orders[i] for i, w in _free(row).items()) and all(
                equal(values[i], _normal(_instantiate(t, values)))
                for i, t in enumerate(row) if not isinstance(t, int)):
            return True
    return False

def _checked_tuple(scope, terms, length=None, *, neutral):
    if type(scope) is not int or scope < 0:
        raise ValueError("Expected a natural scope")
    if not isinstance(terms, tuple) or not terms or length is not None and len(terms) != length:
        raise ValueError("Expected a nonempty tuple of the system length")
    for t in terms:
        syntax._check(t, scope, root=neutral)
    return tuple(syntax.pad(t, {}) for t in terms)


class System:
    """List of (scope, tuple) pairs for neutral substitutions or switch laws."""

    def __init__(self, premises):
        self.initial = []
        self.length = None
        for scope, terms in premises:
            checked = _checked_tuple(scope, terms, self.length, neutral=True)
            self.length = len(checked)
            self.initial.append(_initial(checked))
        if not self.initial:
            raise ValueError("Expected at least one premise")

    def forces(self, scope, target):
        """Does every passive comparison true on the premises hold at target?

        Quantify over every Simple candidate, equivalently every recoverable
        candidate. The target tuple is normal but can have leading lambdas.
        """
        values = _checked_tuple(scope, target, self.length, neutral=False)
        return _fits(self.initial, values, lambda u, v: u == v)

    def independent(self, orders):
        """Specialize forces to independent names at the requested widths."""
        if len(orders) != self.length or any(type(w) is not int or w < 0 for w in orders):
            raise ValueError("Expected one natural width per slot")
        return any(len(_free(row)) == self.length for row in descriptions(self.initial, orders))

    def common(self, arity, pair):
        """Truth at every Simple solution of a T I = a T L for each premise T.

        Either side of the conclusion may be any normal form on the prefix
        names. For an actual equation require neutral sides before closure.
        """
        if type(arity) is not int or arity <= 0:
            raise ValueError("Expected a positive arity")
        _checked_tuple(arity, pair, 2, neutral=False)
        first = arity - 1
        node = f"head{first}"
        ident = ("lambda", ("bound0",))
        other = ("lambda", ident)

        def equal(u, v):
            if u[0] != v[0]:
                return False
            if u[0] == node:
                if not all(equal(x, y) for x, y in zip(u[1:-1], v[1:-1], strict=True)):
                    return False
                if equal(u[-1], v[-1]):
                    return True
                if (u[-1], v[-1]) not in ((ident, other), (other, ident)):
                    return False
                return _fits(self.initial, u[1:-1], equal)
            return all(equal(x, y) for x, y in zip(u[1:], v[1:], strict=True))

        return equal(*(syntax.pad(t, {first: self.length + 1}) for t in pair))
