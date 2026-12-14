"""C146–147. Membership in a tuple of continuation patterns.

Each pattern is (head, list1, ..., listk). A nonnegative index names a
shared parameter. Each nonempty tuple listi gives the parameters in the
application z_i listi under k binders. For example ((0, (0,)),)
denotes the singleton pattern lambda z. y (z y).
"""

from operator import eq

import point_syntax as syntax
import point_widths as widths


def _check(patterns):
    def index(x):
        return type(x) is int and x >= 0

    if not isinstance(patterns, tuple) or not patterns:
        raise ValueError("Expected a nonempty tuple of patterns")
    for p in patterns:
        if not isinstance(p, tuple) or not p or not index(p[0]):
            raise ValueError("Expected a pattern headed by a parameter")
        for xs in p[1:]:
            if not isinstance(xs, tuple) or not xs or not all(map(index, xs)):
                raise ValueError("Expected a nonempty tuple of parameters")


def _bind(k, t):
    for _ in range(k):
        t = ("lambda", t)
    return t


class _Mismatch(Exception):
    pass


def _lower(t, drop, depth=0):
    """Discard surrounding binders, retaining any further external locals."""
    op, *args = t
    if op.startswith("bound"):
        i = int(op[5:])
        if depth <= i < depth + drop:
            raise _Mismatch
        return (f"bound{i-drop}",) if i >= depth + drop else t
    return (op, *(_lower(x, drop, depth + (op == "lambda")) for x in args))


def _collect(t, lists, values, depth=0):
    """Collect visible slots and return the body with continuations reset."""
    if t[0] == "lambda":
        return ("lambda", _collect(t[1], lists, values, depth + 1))
    _, h, args = widths._parts(t)
    if h[0].startswith("bound"):
        i = int(h[0][5:]) - depth
        if 0 <= i < len(lists):
            xs = lists[-1-i]
            if len(args) < len(xs):
                raise _Mismatch
            for v, u in zip(xs, args):
                values.setdefault(v, _lower(u, depth + len(lists)))
            args = args[len(xs):]
    else:
        # A node has children before any arguments in its outer spine.
        h = (h[0], *(_collect(x, lists, values, depth) for x in h[1:]))
    return widths._apply(h, (_collect(x, lists, values, depth) for x in args))


def _instantiate(pattern, values):
    head, *lists = pattern
    k = len(lists)
    f = syntax._shift(values[head], k)
    for i, xs in enumerate(lists):
        z = (f"bound{k-1-i}",)
        arg = widths._apply(z, (syntax._shift(values[j], k) for j in xs))
        # arg is neutral, so substitution preserves normality.
        f = widths._contract(f[1], arg) if f[0] == "lambda" else ("app", f, arg)
    return _bind(k, f)


def match(patterns, displays, equal=eq):
    """Test a checked display tuple using its recursive comparison operation."""
    _check(patterns)
    if len(patterns) != len(displays):
        raise ValueError("Expected one display per pattern")
    values, hidden = {}, {}
    for p, t in zip(patterns, displays):
        h, *lists = p
        k = len(lists)
        for _ in lists:
            if t[0] != "lambda":
                return False
            t = t[1]
        try:
            body = _collect(t, lists, values)
        except _Mismatch:
            return False
        if h not in hidden or k < hidden[h][0]:
            hidden[h] = k, _bind(k, body)
    for h, (_, f) in hidden.items():
        values.setdefault(h, f)
    for p in patterns:
        for xs in p[1:]:
            for x in xs:
                values.setdefault(x, ("lambda", ("bound0",)))
    return all(equal(t, _instantiate(p, values)) for t, p in zip(displays, patterns))


def member(scope, patterns, terms):
    """Test ordinary normal terms in point_syntax format, without nodes."""
    _check(patterns)
    ts = widths._checked_tuple(scope, terms, len(patterns), neutral=False)
    return match(patterns, ts)
