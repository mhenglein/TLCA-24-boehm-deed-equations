"""C129. All common beta-normal consequences of the three sharing laws.

Use the de Bruijn conventions of point_syntax. The first prefix
variable is the candidate. The other variables are free at a solution.
Both readers must accept for a common consequence.
"""
from __future__ import annotations

import point_syntax as syntax


_ID = ("lambda", ("bound0",))
_CONST = ("lambda", _ID)


def _occurs(t, index=0):
    if t[0].startswith("bound"):
        return int(t[0][5:]) == index
    return any(_occurs(x, index + (t[0] == "lambda")) for x in t[1:])


def _vacuous(t):
    return t[0] == "lambda" and not _occurs(t[1])


def _canonical(tree, node, *, erase):
    def vacuous_data(d):
        return d[0] == node and _vacuous(d[1])

    def expanded(d):
        if d[0] != "lambda" or d[1][0] != "app":
            return False
        _, op, arg = d[1]
        return arg == ("bound0",) and vacuous_data(op) and not _occurs(op)

    def periodic(d):
        if d[0] != node:
            return False
        _, t, last = d
        if erase and _vacuous(t):
            return True
        if t == last:
            return True
        # The alternate-literal test adds no case to these particular
        # laws. A switch on t requires a node, unequal to both literals.
        # Neither literal can pass the vacuous-data test for last.
        return vacuous_data(last) and (expanded(t) or not erase and vacuous_data(t))

    def visit(d):
        if d[0] == node:
            t = visit(d[1])
            if erase and _vacuous(t):
                return node, t, _ID
            last = visit(d[2])
            if last == _CONST and periodic(t):
                last = _ID
            return node, t, last
        return (d[0], *(visit(x) for x in d[1:]))

    return visit(tree)


def answers(arity, pair):
    """Return the two class bits in order (A, E) for two normal forms."""
    if type(arity) is not int or arity < 1:
        raise ValueError("Expected a positive prefix length")
    if not isinstance(pair, tuple) or len(pair) != 2:
        raise ValueError("Expected two terms")
    for t in pair:
        syntax._check(t, arity)
    first = arity - 1
    left, right = (syntax.pad(t, {first: 2}) for t in pair)

    def value(erase):
        def read(t):
            return _canonical(t, f"head{first}", erase=erase)
        return read(left) == read(right)

    return value(False), value(True)


def common(arity, pair):
    return all(answers(arity, pair))


def encoded(arity, pair):
    """The two probe bits on a promised equation before prefix closure."""
    if type(arity) is not int or arity < 2:
        raise ValueError("The two-probe statement uses at least two names")
    syntax._check_equations(arity, pair)
    return answers(arity, pair)
