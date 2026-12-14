"""Raw normal bodies, the two separate failures and a reference check."""
from itertools import product
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "experiments"))
import point_sharing as sharing
from point_periods import Child, Grammar, Literal

I, L = (0,), ((0,),)


def call(t, x, y):
    return ((t, x), y)


def child(a, y, z):
    # The argument y below a new unused binder is shifted by one.
    return call(a, (y+1,), z)


def ext(t):
    # t is an index
    return ((t+1, 0),)


def switch(a, t):
    return (call(a, t, I), call(a, t, L))


def pack(parts):
    """Prefix names a,b. Each (width, sides) has local arguments."""
    result = (0, 0)
    for width, sides in parts:
        for _ in range(width):
            sides = tuple((x,) for x in sides)
        result = tuple(zip(result, sides, strict=True))
    return result


def laws(n):
    # y,z,w at width three. u,v,z,w at width four.
    diagonal = switch(n, call(n, 0, 0))
    a3 = n+2
    together = switch(a3, call(a3, child(a3, 2, 1), child(a3, 2, 0)))
    a4 = n+3
    expanded = ((child(a4+1, 4, 2), 0),)
    split = switch(a4, call(a4, expanded, child(a4, 2, 0)))
    return [(1, diagonal), (3, together), (4, split)]


class SharingTests(unittest.TestCase):
    def test_packed_inputs(self):
        for n in range(2, 8):
            self.assertEqual(sharing.encoded(n, pack(laws(n))), (True, True))
            a3 = n+2
            erase = (child(a3, 2, 1), child(a3, 2, 0))
            self.assertEqual(sharing.encoded(n, pack([(3, erase)])), (False, True))
            a4 = n+3
            independent = switch(a4, call(a4, child(a4, 3, 1), child(a4, 2, 0)))
            self.assertEqual(sharing.encoded(n, pack([(4, independent)])), (True, False))
            self.assertEqual(sharing.encoded(n, ((0, 0), (0, ext(0)))), (False, False))

    def test_one_change(self):
        for n in range(2, 8):
            a = n+1
            bare = child(a, 2, 0)
            altered = call(a, (ext(3),), 0)
            for last, bit in ((bare, True), (altered, False)):
                extra = switch(a, call(a, child(a, 2, 1), last))
                pair = pack(laws(n) + [(2, extra)])
                self.assertEqual(sharing.encoded(n, pair), (True, bit))

    def test_vacuity(self):
        # lambda x. a (lambda d.b) x is vacuous only after erasure.
        data = (call(2, (2,), 0),)
        self.assertEqual(sharing.answers(2, switch(1, data)), (False, True))
        # The eta shape alone is insufficient if the node depends on x.
        uses_x = ((call(2, (1,), I), 0),)
        stable = ((child(2, 1, I), 0),)
        v = child(1, 0, I)
        for term, answer in ((uses_x, False), (stable, True)):
            self.assertEqual(sharing.answers(2, switch(1, call(1, term, v))),
                             (answer, answer))
        # At a vacuous data node the raw comparison can fail. The
        # erasing reader still accepts the parent switch.
        self.assertEqual(sharing.answers(2, switch(1, v)), (False, True))

    def test_direct_recursion(self):
        # Independent kernel on the fragment of binary nodes and four
        # atoms b,I,L,W(b). No canonicalization or expansion is needed.
        w = (1,)  # L=W(I) is vacuous too.
        leaves = (0, I, L, w)
        nodes = tuple(call(1, t, l) for t, l in product(leaves, repeat=2))

        def raw(erase, x, y):
            def flagged(t):
                return t not in leaves and t[0][1] in (L, w)

            def passes(t):
                if t in leaves:
                    return False
                u, v = t[0][1], t[1]
                if erase and u in (L, w):
                    return True
                options = [v]
                if v in (I, L) and passes(u):
                    options.append(I if v == L else L)
                return any(raw(erase, u, z) or (not erase and flagged(u) and flagged(z))
                           for z in options)

            if x in leaves or y in leaves:
                return x == y
            t, l, r, h = x[0][1], x[1], y[0][1], y[1]
            return raw(erase, t, r) and (erase and t in (L, w) or raw(erase, l, h) or
                                         (l, h) in ((I, L), (L, I)) and passes(t))

        for t, l in product(leaves+nodes, repeat=2):
            pair = switch(1, call(1, t, l))
            self.assertEqual(sharing.answers(2, pair),
                             tuple(raw(e, *pair) for e in [False, True]))
        for x, y in product(nodes, repeat=2):
            self.assertEqual(sharing.answers(2, (x, y)),
                             tuple(raw(e, x, y) for e in [False, True]))

    def test_period_copy_and_alternate(self):
        leaf = (Literal(0, I), Literal(1, I), Literal(2, I))
        shared = (Child((0, 1), 0),)
        base = (Literal(0, I), Literal(1, I))
        u, v = ((call(1, I, I), x) for x in (L, I))
        pair = tuple((call(1, u, v), l) for l in (I, L))
        for rules, result in (([base, shared], True), ([shared], False)):
            self.assertEqual(Grammar(2, rules, [[leaf]]).common(2, pair), result)

    def test_domain(self):
        self.assertTrue(sharing.common(1, (0, ((((2, 1), 0),),))))
        for args in [(1, (0, 0)), (True, (0, 0)), (2, (0, I)),
                     (2, (0, (I, 1))), (2, (0, 2))]:
            with self.assertRaises(ValueError):
                sharing.encoded(*args)
