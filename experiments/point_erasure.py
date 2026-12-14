"""C103. Common normal consequences of a particular open erasure law.

Use the de Bruijn body syntax of point_syntax.py. The pattern has just
one free name. Its occurrences at masked fields can be applied and under
lambdas. The first prefix name in a comparison is the candidate.
"""
from __future__ import annotations

from typing import NamedTuple

import point_syntax as syntax


def _parts(t):
    count = 0
    while t[0] == "lambda":
        count += 1
        t = t[1]
    args = []
    while t[0] == "app":
        args.append(t[2])
        t = t[1]
    # Node payloads and rigid prefix tags are opaque along a trial.
    index = int(t[0][5:]) if t[0].startswith("bound") else None
    return count, index, tuple(reversed(args))


def _extra(args, count):
    if not count:
        return args
    old = tuple(syntax._shift(t, count) for t in args)
    return old + tuple((f"bound{i}",) for i in reversed(range(count)))


def _mentions(t, index):
    if t[0] in ("head0", f"bound{index}"):
        return True
    return any(_mentions(q, index + (t[0] == "lambda")) for q in t[1:])


class Stage(NamedTuple):
    binders: int
    head: int
    count: int
    project: int | None


def _mismatch(p, q, skip, depth):
    k, i, u = _parts(p)
    r, j, v = _parts(q)
    n = max(k, r)
    u = _extra(u, n-k)
    v = _extra(v, n-r)
    # Head labels count path binders from the outside, starting at zero.
    h = depth + k - 1 - i
    if j is None or depth + r - 1 - j != h or len(u) != len(v):
        return (Stage(n, h, len(u), None),)
    for pos, (a, b) in enumerate(zip(u, v)):
        if pos not in skip:
            rest = _mismatch(a, b, (), depth+n)
            if rest:
                return (Stage(n, h, len(u), pos),) + rest
    return ()


class Pattern:
    def __init__(self, term):
        syntax._check(term, 1)
        self.tree = syntax.pad(term, {})
        k, i, args = _parts(self.tree)
        if i is None or i >= k:
            raise ValueError("Expected a bound root")
        self.holes = {j for j, arg in enumerate(args) if _parts(arg)[1] is None}
        if not self.holes:
            raise ValueError("No wildcard fields")
        if any(_mentions(t, i) for j, t in enumerate(args) if j not in self.holes):
            raise ValueError("Fixed fields must omit the parameter and the root binder")
        self.last = max(self.holes)
        self.head = k - i - 1

    def path(self, t):
        """Mismatch path on a parsed node argument, empty for alignment."""
        return _mismatch(self.tree, t, self.holes, 0)

    def record(self, t):
        """Literal surviving fields after padding to the final wildcard."""
        if self.path(t):
            return None
        r, _, args = _parts(t)
        pad = max(0, self.last + 1 - len(args))
        visible = tuple(u for i, u in enumerate(_extra(args, pad)) if i not in self.holes)
        return r + pad, visible

    def common(self, arity, pair):
        """Does this equation hold at every closed solution of the law?"""
        syntax._check_equations(arity, pair)
        node = f"head{arity - 1}"

        def equal(x, y):
            if x[0] != y[0]:
                return False
            if x[0] == node:
                a, b = self.record(x[1]), self.record(y[1])
                if a is not None and b is not None:
                    return a == b
            return all(equal(u, v) for u, v in zip(x[1:], y[1:], strict=True))

        return equal(*(syntax.pad(t, {arity-1: 1}) for t in pair))


# Construct the typed mismatch trial in named syntax. B denotes the
# injective cell operator. Tests keep it as a fresh symbol.
def _app(f, *args):
    for x in args:
        f = (f, x)
    return f


def _lam(names, body):
    for name in reversed(names):
        body = ("lambda", name, body)
    return body


def _box(t):
    return ("B", t)


_D = _box(_lam(["i"], "i"))


def trial(path):
    """List E_0 for a nonempty mismatch path, with B as the sole symbol."""
    width = max(step.count for step in path) + 1
    action_vars = [f"a{i}" for i in range(len(path))]
    slots = [f"s{i}" for i in range(width)]
    first = sum(step.binders for step in path)
    stages = {}
    for j in reversed(range(len(path))):
        step = path[j]
        first -= step.binders
        new = []
        for h in range(first, first + step.binders):
            actions = []
            for k, item in enumerate(path):
                if item.project is None:
                    action = _D if h == item.head else _box("v")
                elif h == item.head:
                    action = _box(_app(slots[item.project], *stages[k+1], _box("v")))
                else:
                    action = _D
                actions.append(action)
            body = _box(_app("c", *actions, *map(_box, slots)))
            new.append(_lam([*slots, "c", "v"], body))
        select = _lam([*action_vars, *slots], _box(action_vars[j]))
        stages[j] = [*new, *([_D] * (width - step.count)), select]
    return stages[0]


def observer(pattern):
    """Visible fields up to the last wildcard with remaining arguments retained."""
    names = [f"y{i}" for i in range(pattern.head)]
    slots = [f"u{i}" for i in range(pattern.last + 1)]
    visible = [t for i, t in enumerate(slots) if i not in pattern.holes]
    keep = _lam(["z"], _app("z", *visible))
    return _lam(["t", *names], _app("t", *names, _lam(slots, _box(keep))))
