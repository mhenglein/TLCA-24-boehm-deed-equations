"""Test normal consequences at the root arities of one equation (C094).

A body is a de Bruijn index, a singleton tuple (lambda), or a pair
(application). Index zero denotes the last prefix name at depth zero.
Each equation is a pair of bodies at the same exact positive arity.
The test only covers the substitutions specified in C094.
"""

from __future__ import annotations


def _spine(t):
    args = []
    while isinstance(t, tuple) and len(t) == 2:
        t, arg = t
        args.append(arg)
    return t, args[::-1]


def _check(t, scope, *, root=False):
    if isinstance(t, tuple) and len(t) == 1 and not root:
        _check(t[0], scope + 1)
        return
    h, args = _spine(t)
    if type(h) is not int or not 0 <= h < scope:
        raise ValueError("Expected a scoped, neutral beta-normal body")
    for x in args:
        _check(x, scope)


def _check_equations(arity, *pairs):
    if type(arity) is not int or arity <= 0:
        raise ValueError("Expected a positive arity")
    for pair in pairs:
        if not isinstance(pair, tuple) or len(pair) != 2:
            raise ValueError("Expected a pair of bodies")
        for t in pair:
            _check(t, arity, root=True)


def profile(pair):
    """Minimum number of arguments of each root letter in a checked pair."""
    lengths = {}
    for t in pair:
        h, args = _spine(t)
        lengths[h] = min(lengths.get(h, len(args)), len(args))
    return lengths


def pad(t, lengths, depth=0):
    """First-order syntax after expanding the designated prefix names."""
    if isinstance(t, tuple) and len(t) == 1:
        return ("lambda", pad(t[0], lengths, depth + 1))
    head, args = _spine(t)
    local = head < depth
    k = 0 if local else lengths.get(head - depth, 0)
    missing = max(0, k - len(args))

    # Keep the old depth for locating binders, then shift the results
    # past the lambdas just inserted. Free names have separate symbols.
    def child(x):
        return _shift(pad(x, lengths, depth), missing) if missing else pad(x, lengths, depth)

    if local:
        out = (f"bound{head}",)
    else:
        children = [child(arg) for arg in args[:k]]
        children.extend((f"bound{i}",) for i in reversed(range(missing)))
        out = (f"head{head - depth}", *children)
    for arg in args[k:]:
        out = ("app", out, child(arg))
    for _ in range(missing):
        out = ("lambda", out)
    return out


def _shift(t, offset, depth=0):
    symbol, *args = t
    if symbol.startswith("bound"):
        index = int(symbol[5:])
        return (f"bound{index + offset}",) if index >= depth else t
    return (symbol, *(_shift(x, offset, depth + (symbol == "lambda")) for x in args))


def _weight(t):
    count, size = int(t[0].startswith("head")), 1
    for child in t[1:]:
        letters, nodes, _ = _weight(child)
        count += letters
        size += nodes
    return count, size, t


def follows(arity, premise, conclusion, *, widths=None):
    """Decide implication above the root arities or other allowed widths.

    Both premise roots must be saturated and at least one must have
    no extra arguments. False refutes unrestricted encoded inclusion.
    True leaves lower orders untested unless all widths are zero.
    """
    _check_equations(arity, premise, conclusion)
    lengths = profile(premise) if widths is None else widths
    for h, n in lengths.items():
        if type(h) is not int or not 0 <= h < arity or type(n) is not int or n < 0:
            raise ValueError("Expected a profile of natural widths in the given arity")
    extras = [len(args) - lengths.get(h, 0) for h, args in map(_spine, premise)]
    if min(extras) != 0:
        raise ValueError("Both roots must be saturated and one exact")
    small, large = sorted((pad(t, lengths) for t in premise), key=_weight)

    def normal(t):
        result = (t[0], *(normal(x) for x in t[1:]))
        # The smaller side cannot contain the larger one.
        return small if result == large else result

    p, q = conclusion
    return normal(pad(p, lengths)) == normal(pad(q, lengths))


def compatible(arity, first, second):
    """Necessary condition only for equality on all closed probes."""
    return follows(arity, first, second) and follows(arity, second, first)


def minimum(arity, equation):
    """Least profile making the two expansions identical, or None.

    A missing entry means width zero. Each coordinate can be minimized
    independently because the set of successful profiles is principal.
    """
    _check_equations(arity, equation)
    widths = {}

    def collect(t, depth):
        if isinstance(t, tuple) and len(t) == 1:
            collect(t[0], depth + 1)
            return
        h, args = _spine(t)
        if h >= depth:
            i = h - depth
            widths[i] = max(widths.get(i, 0), len(args))
        for x in args:
            collect(x, depth)

    p, q = equation
    collect(p, 0)
    collect(q, 0)
    if pad(p, widths) != pad(q, widths):
        return None
    result = {}
    for h, n in widths.items():
        for j in range(n + 1):
            w = {**widths, h: j}
            if pad(p, w) == pad(q, w):
                if j:
                    result[h] = j
                break
    return result


def viable(arity, first, second):
    """Also check agreement of reflexivity at all expansion profiles.

    A failure rules out equality. With distinct roots this decides
    unrestricted equality. Other passes may still require lower orders.
    """
    _check_equations(arity, first, second)
    if len(profile(first)) == 2 or len(profile(second)) == 2:
        return first == second or first == second[::-1]
    return compatible(arity, first, second) and minimum(arity, first) == minimum(arity, second)
