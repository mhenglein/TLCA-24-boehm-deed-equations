"""Bounded checks for C103 using an independent, named beta reducer."""
from __future__ import annotations

import importlib.util
from itertools import product
from pathlib import Path
import sys
import unittest

EXPERIMENTS = Path(__file__).resolve().parents[1] / "experiments"
sys.path.insert(0, str(EXPERIMENTS))
import point_erasure as laws
import point_syntax as syntax

_spec = importlib.util.spec_from_file_location("named", EXPERIMENTS / "open-inputs/check.py")
named = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(named)
app, lam, I = named.app, named.lam, named.I
P = lam("x", app("x", "y"))
Q = lam("xz", app("x", "y", "z"))
R = lam("xz", app("x", "y"))
S = lam("xz", app("x", "z", "y"))
A = lam("u", app("J", "u"))


def nf(t):
    for _ in range(150):
        u = named.step(t)
        if u is None:
            return named.alpha(t)
        t = u
    raise AssertionError("inconclusive reduction")


def make(p):
    return laws.Pattern(named.alpha(p, ("y",)))


def top(t):
    return syntax.pad(named.alpha(t, ("b", "a")), {1: 1})


def body(t):
    return named.alpha(app("a", t), ("b", "a"))


def at_reader(t):
    return named.subst(t, "a", A)


class ErasureTests(unittest.TestCase):
    def test_promises(self):
        bad = ["y", I, lam("x", app("x", "y", "x")),
               lam("x", app("x", "y", lam("w", app("w", "y")))),
               lam("x", app("x", "y", app(I, "x")))]
        for p in bad:
            with self.assertRaises(ValueError):
                make(p)
        with self.assertRaises(ValueError):
            make(P).common(2, ((0,), (1, 0)))
        with self.assertRaises(ValueError):
            make(P).common(1, ((0, 1), 0))

    def test_mismatch_trials(self):
        # Distinct heads, opaque nodes and tails, both arity directions,
        # a shifted local, and a path using the same outer head twice.
        repeated = lam("xz", app("x", "y", app("z", app("z", I))))
        examples = [(P, I), (P, lam("x", app("x", I, I))), (P, "b"),
                    (P, "a"), (P, app("a", "b")), (P, lam("x", app("b", "x"))),
                    (Q, lam("xz", app("z", "x", I))),
                    (Q, lam("xz", app("x", I, "x"))),
                    (Q, lam("xz", app("x", I, I))),
                    (Q, lam("xz", app("x", I, app("z", I)))),
                    (S, I), (lam("x", app("x", "y", I, I)), I),
                    (repeated, lam("xz", app("x", I, app("z", app("z", "z"))))),
                    (repeated, lam("xz", app("x", I, app("z", "z"))))]
        for pattern, actual in examples:
            pat = make(pattern)
            path = pat.path(top(actual))
            self.assertTrue(path, (pattern, actual))
            args = laws.trial(path)
            self.assertEqual(set().union(*map(named.free, args)), {"B"})
            ref = nf(app(pattern, *args))
            self.assertIsInstance(ref, tuple)
            self.assertEqual(len(ref), 1)
            self.assertEqual(ref, nf(app(named.subst(pattern, "y", I), *args)))
            outs = []
            for z in ("m", "n"):
                self.assertEqual(nf(app(pattern, *args, app("B", z))),
                                 nf(app(named.subst(pattern, "y", I), *args, app("B", I))))
                outs.append(nf(app(at_reader(actual), *args, app("B", z))))
            self.assertNotEqual(*outs, msg=(pattern, actual))

    def test_visible_fields(self):
        eta_z = lam("w", app("z", "w"))
        extra = lam("xz", app("x", "a", eta_z))
        many = lam("xzw", app("x", "z", "y"))
        first = lam("wzx", app("x", "y", "z"))
        table = [
            (P, [lam("x", app("x", t)) for t in ("b", "x", "a", app("x", "x"))]
             + [extra, lam("xz", app("x", "a", "z"))]),
            (Q, [lam("x", app("x", "b")), extra, lam("xz", app("x", "a", "z"))]),
            (R, [I, lam("xz", app("x", "z")), lam("xzw", app("x", "a", "w"))]),
            (S, [lam("xz", app("x", "z", I)), lam("xz", app("x", eta_z, "a"))]),
            (many, [I, lam("xz", app("x", "z")), lam("xzw", app("x", "z", "w"))]),
            (first, [lam("wzx", app("x", I, "z")), lam("wzx", app("x", "a", eta_z))])]
        bridge = lam("xzu", app("x", "y", "z", "y"))
        table.append((bridge, [lam("x", app("x", I)),
                               lam("xzu", app("x", I, "z", "u")),
                               lam("xzu", app("x", I, eta_z, "u"))]))
        for pattern, terms in table:
            pat = make(pattern)
            outputs = {}
            for term in terms:
                self.assertIsNotNone(pat.record(top(term)), (pattern, term))
                outputs[term] = nf(app(laws.observer(pat), at_reader(term)))
            for x, y in product(terms, repeat=2):
                answer = pat.common(2, (body(x), body(y)))
                self.assertEqual(answer, outputs[x] == outputs[y], (pattern, x, y))
        # Q needs to retain its last binder even though the argument η-contracts.
        self.assertFalse(make(Q).common(2, (body(lam("x", app("x", I))),
                                           body(lam("xz", app("x", I, "z"))))))
        self.assertTrue(make(R).common(2, (body(I), body(lam("xz", app("x", "x"))))))

    def test_contexts(self):
        # The same difference below two lambdas. One wildcard can depend
        # on a binder outside the node and one on its internal binder.
        pat = make(lam("x", app("x", lam("u", app("y", "u", "x")))))

        def arm(t):
            u = lam("x", app("x", t))
            return named.alpha(app("b", lam("ij", app("a", u))), ("b", "a"))

        self.assertTrue(pat.common(2, (arm("x"), arm(app("j", "i")))))
        self.assertFalse(pat.common(2, (arm("a"), 0)))
        self.assertTrue(pat.common(2, ((0, 1), (0, ((2, 0),)))))
        self.assertFalse(pat.common(2, ((0, 0), (0, ((1, 0),)))))


if __name__ == "__main__":
    unittest.main()
