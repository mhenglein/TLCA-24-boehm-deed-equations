"""Finite checks for C123–C125, including independent finite quotients."""
from itertools import product
from math import prod
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "experiments"))
from point_periods import Child, Grammar, Literal, Neutral
import point_widths as widths

I, L = (0,), ((0,),)


def call(*args):
    out = 1
    for x in args:
        out = out, x
    return out


def switch(*data):
    return call(*data, I), call(*data, L)


def one_child(*rules):
    return Grammar(1, [(Child((0,), 0),)], [rules])


class PeriodTests(unittest.TestCase):
    def test_primes(self):
        for d in range(5):
            primes = (2, 3, 5, 7)[:d]
            for bits in product((False, True), repeat=d):
                blocks = [[bit] + [True]*(p-1) for bit, p in zip(bits, primes)]
                for p, expected in zip(primes, bits):
                    state = blocks
                    for _ in range(prod(primes)//p):
                        state = [b[1:] + b[:1] for b in state]
                    self.assertEqual(state == blocks, expected)

    def test_two_quotients(self):
        # Controls 0,1,2. Merge independently in the actual two stages
        # and compare to the existential test on raw representatives.
        for enabled in range(2):
            for raw in product(range(2), repeat=6):
                fields = [(i % 3, v) for i, v in enumerate(raw)]
                for i in (0, 3):
                    if enabled:
                        p, q = fields[i:i+2]
                        fields = [p if x == q else x for x in fields]
                for j in range(3):
                    domain = (0, 1) if enabled and j < 2 else (j,)
                    expected = any(raw[t] == raw[t+3] for t in domain)
                    self.assertEqual(fields[j] == fields[j+3], expected)
                    if enabled:
                        self.assertEqual(fields[0], fields[1])
                        self.assertEqual(fields[3], fields[4])

    def test_self_call(self):
        system = one_child((Neutral((0,), 1, (0,)), Literal(1, I)))
        # A spine passes precisely if its outer control is I or it
        # strips a run of L's and reaches I before another argument.
        for depth in range(6):
            for args in product((0, I, L), repeat=depth):
                t = 0
                for x in args:
                    t = call(t, x)
                expected = next((x == I for x in reversed(args) if x != L), False)
                self.assertEqual(system.common(2, switch(t)), expected)
                self.assertFalse(system.common(2, switch((t, 0))))
        # y remains local. Test the eta-expanded and partial calls too.
        under_binder = tuple((((2, ((2, 0), I)), x),) for x in (I, L))
        self.assertTrue(system.common(2, under_binder))
        expanded = ((((2, 1), I), 0),)
        self.assertFalse(system.common(2, switch(expanded)))
        self.assertTrue(system.common(2, ((1, 0), (((2, 1), 0),))))

    def test_recursive(self):
        leaf = Neutral((0, 1), 1, (0, 0))
        step = (Child((0,), 0), Literal(1, L))
        system = one_child((leaf,), step)
        t = call(0, 0)
        u = call(0, L)
        # No base case gives no match, even for the recursive spine.
        empty = one_child(step)
        for _ in range(12):
            self.assertTrue(system.common(2, switch(t)))
            self.assertFalse(system.common(2, switch(u)))
            self.assertFalse(empty.common(2, switch(t)))
            t, u = call(t, L), call(u, L)
        # Unchanged control fails at the leaf, opposite literal passes
        # because the data trigger a crossing by a different production.
        via_alt = Grammar(1, [(Literal(0, I),), (Child((0,), 0),)], [[(leaf,)]])
        self.assertTrue(via_alt.common(2, switch(call(I, L))))
        self.assertFalse(via_alt.common(2, switch(call(L, I))))

    def test_independent_states(self):
        left = [(Literal(0, I), Literal(1, L), Literal(2, L))]
        right = [(Neutral((0, 1, 2), 1, (0, 0, 0)),)]
        branches = [(Child((0,), 0), Child((1,), 1))]
        s = Grammar(2, branches, [left, right])
        t, u = call(I, L, L), call(0, 0, 0)
        self.assertTrue(s.common(2, switch(t, u)))
        self.assertFalse(s.common(2, switch(u, t)))
        repeat = Grammar(2, [(Child((0, 1), 0),)], [right])
        self.assertTrue(repeat.common(2, switch(u, u)))
        self.assertFalse(repeat.common(2, switch(u, call(I, I, I))))

    def test_neutral_blocks(self):
        # Eliminate one child with a fixed third field. Compare the
        # remaining two fields to the passive decision procedure.
        premise = (0, (0, I))
        sys1 = widths.System([(1, premise)])
        sys2 = Grammar(2, [(Child((0,), 0), Literal(1, I))],
                       [[(Neutral((0, 1), 1, premise), Literal(2, I))]])
        for u, v in product((0, I, L, (0, I), (0, 0), ((1, 0),)), repeat=2):
            self.assertEqual(sys2.common(2, switch(call(u, v, I), I)), sys1.forces(1, (u, v)))

    def test_promises(self):
        for bad in [(), (Child((0,), 0),), (Literal(0, 0),), (Literal(0, (I, I)),),
                    (Neutral((0,), 1, (I,)),), (Neutral((0, 0), 1, (0, 0)),),
                    (Neutral((True,), 1, (0,)),)]:
            with self.assertRaises(ValueError):
                Grammar(1, [bad])
        with self.assertRaises(ValueError):
            one_child((Literal(0, I),))
        for arity, pair in [(0, (0, 0)), (1, (0, 1)), (2, ((I, I), I))]:
            with self.assertRaises(ValueError):
                Grammar(1, []).common(arity, pair)
