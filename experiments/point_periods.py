"""C125. Common normal consequences for finite grammars of nested calls.

Source syntax and de Bruijn conventions are those of point_syntax.
A production is a tuple of groups partitioning the positions, numbered
from zero. Neutral takes the indicated tuple on its own free names.
Child repeats one saturated call at all its positions. Its state is
an index in children. Each new occurrence uses fresh parameters.
A state is an iterable of productions, with only finite trees accepted.
"""
from __future__ import annotations

from dataclasses import dataclass
from functools import lru_cache

import point_syntax as syntax
import point_widths as widths


@dataclass(frozen=True)
class Neutral:
    slots: tuple
    scope: int
    expressions: tuple


@dataclass(frozen=True)
class Literal:
    slot: int
    value: object


@dataclass(frozen=True)
class Child:
    slots: tuple
    state: int


def _compile(rule, size, states):
    seen = set()
    if not isinstance(rule, tuple):
        raise ValueError("Expected a tuple of groups")
    for group in rule:
        if not isinstance(group, (Neutral, Literal, Child)):
            raise ValueError("Unknown production group")
        slots = (group.slot,) if isinstance(group, Literal) else group.slots
        if not isinstance(slots, tuple) or not slots:
            raise ValueError("Expected a nonempty tuple of slots")
        for i in slots:
            if type(i) is not int or not 0 <= i < size or i in seen:
                raise ValueError("Invalid slot or repeated position")
            seen.add(i)
        if isinstance(group, Child):
            if type(group.state) is not int or not 0 <= group.state < states:
                raise ValueError("Unknown child state")
            yield group
        elif isinstance(group, Literal):
            syntax._check(group.value, 0)
            yield Literal(group.slot, syntax.pad(group.value, {}))
        else:
            ts = widths._checked_tuple(group.scope, group.expressions, len(slots), neutral=True)
            yield slots, widths._initial(ts)
    if len(seen) != size:
        raise ValueError("Unspecified position")


class Grammar:
    def __init__(self, m, start, children=()):
        if type(m) is not int or m < 1:
            raise ValueError("Expected a positive data width")
        self.m = m
        children = tuple(children)

        def compile_state(rules, size):
            return tuple(tuple(_compile(rule, size, len(children))) for rule in rules)

        self.start = compile_state(start, m)
        self.children = tuple(compile_state(s, m+1) for s in children)

    def common(self, arity, pair):
        """Test one comparison over Simple solutions of order at least m+1.

        The first prefix variable is the candidate. For encoded inputs
        require two neutral roots before wrapping the arity binders.
        """
        if type(arity) is not int or arity <= 0:
            raise ValueError("Expected a positive prefix length")
        widths._checked_tuple(arity, pair, 2, neutral=False)
        ident = ("lambda", ("bound0",))
        other = ("lambda", ident)
        opposite = {ident: other, other: ident}
        first = arity - 1
        node = f"head{first}"

        def match(group, values):
            if isinstance(group, Literal):
                return equal(values[group.slot], group.value)
            if isinstance(group, Child):
                child = values[group.slots[0]]
                if child[0] != node or any(not equal(child, values[i]) for i in group.slots[1:]):
                    return False
                rules = self.children[group.state]
                if accepts(rules, child[1:]):
                    return True
                alt = opposite.get(child[-1])
                if alt is None:
                    return False
                changed = (*child[:-1], alt)
                return equal(child, changed) and accepts(rules, changed[1:])
            slots, desc = group
            return widths._fits((desc,), tuple(values[i] for i in slots), equal)

        @lru_cache(None)
        def accepts(rules, values):
            return any(all(match(g, values) for g in rule) for rule in rules)

        @lru_cache(None)
        def equal(u, v):
            if u[0] != v[0]:
                return False
            if u[0] != node:
                return all(equal(x, y) for x, y in zip(u[1:], v[1:], strict=True))
            if not all(equal(x, y) for x, y in zip(u[1:-1], v[1:-1], strict=True)):
                return False
            if equal(u[-1], v[-1]):
                return True
            return opposite.get(u[-1]) == v[-1] and accepts(self.start, u[1:-1])

        return equal(*(syntax.pad(t, {first: self.m+1}) for t in pair))
