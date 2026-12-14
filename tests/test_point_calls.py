"""Bounded checks for C154–C156 with actual lambda terms and a head machine."""

import importlib.util
from itertools import product
from pathlib import Path
import unittest

_check = Path(__file__).resolve().parents[1] / "experiments/open-inputs/check.py"
_spec = importlib.util.spec_from_file_location("named", _check)
named = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(named)
app, lam, I, K = named.app, named.lam, named.I, named.K


def head(t, limit=300_000):
    """Weak head evaluation by closures. No special cases for markers."""
    env, stack = {}, []
    for _ in range(limit):
        if isinstance(t, str):
            if t not in env:
                return t, len(stack)
            t, env = env[t]
        elif len(t) == 2:
            stack.append((t[1], env))
            t = t[0]
        elif stack:
            _, x, t = t
            env = {**env, x: stack.pop()}
        else:
            return "lambda", 0
    raise AssertionError("UNKNOWN: head evaluation budget exhausted")


def ignore(n, t):
    return lam(["ignored"] * n, t)


def profile_list(d, accepted):
    b = 3 * d**2
    markers = [ignore(3 * d * j, I) for j in range(1, d + 1)]
    yes = {1 + 3 * d * j - d - diff for j, diff in accepted}
    return markers + [ignore(b-i, I if i in yes else "r") for i in range(1, b+1)]


def path_list(m, path):
    d, b = 3 * m, 9 * m
    fields = [f"w{i}" for i in range(m * 9)]
    marker = lam(fields + ["c"], app("c", *fields))
    body = I if not path else app(fields[path[0]], *path_list(m, path[1:]))
    handlers = [lam(fields, ignore(b-i, body)) for i in range(1, b+1)]
    return [marker] * d + handlers


def detector(m):
    # Share equal argument lists, avoiding expansion under the unused handlers.
    lists = [path_list(m, p) for p in product(range(m), repeat=m)]
    return lambda t: app(*(app(t, *args) for args in lists))


class Calls(unittest.TestCase):
    def test_profile(self):
        for d in (2, 4, 6):
            pairs = {(j+1, l-n) for n in range(1, d) for j in range(n) for l in range(d)}
            for subset in (set(), pairs, {(j, l) for j, l in pairs if (j+l) % 3 == 1}):
                args = profile_list(d, subset)
                for n in range(1, d):
                    inputs = list("abcdef"[:n])
                    for j, l in product(range(n), range(d)):
                        t = lam(inputs, app(inputs[j], *(["a"] * l)))
                        ans = ("pass", 0) if (j+1, l-n) in subset else ("r", 1)
                        self.assertEqual(head(app(t, *args, "pass")), ans)
                self.assertEqual(head(app("external", *args))[0], "external")

    def test_paths(self):
        # For these finite examples bound the depth, binders and arities
        # separately. The proof uses a common larger syntactic size bound.
        detect = detector(4)
        proxy = lam("t", app("q", "t", app("v", detect("t"))))
        samples = [I, K, "x", "h", app("h", I), lam("x", app("x", "h")),
                   lam("uv", app("u", "v", app("u", "v"))),
                   lam("uv", app("u", "v", app("u", "w"))),
                   lam("x", app("x", lam("x", app("x", "x")))),
                   lam("x", app("x", I, I, lam("z", app("z", app("z", "y"))))),
                   lam("xy", app("x", "y"))]
        for t in samples:
            self.assertIsNone(named.step(t))
            res = head(app(lam("h", app(detect(t), "pass")), proxy))
            self.assertEqual(res == ("pass", 0), not named.free(t))
            if named.free(t):
                self.assertIn(res[0], (named.free(t) - {"h"}) | {"q"})

    def test_overlap(self):
        eta = lam("xy", app("x", "y"))
        self.assertIs(named.compare(eta, I, 20), False)
        # The two arguments can give different orders at the same d.
        d = lam("t", app("t", "rigid"))
        self.assertEqual(head(app(d, I)), ("rigid", 0))
        self.assertEqual(head(app(d, eta)), ("lambda", 0))
        # Check an actual promise with the three overlapping words.
        for arity in (2, 4):
            xs = ["a", *[f"y{i}" for i in range(arity-2)], "b"]
            row = lam("r", app("r", *xs))
            markers = [lam(xs, x) for x in xs]
            for last in (I, named.J):
                body = app("b", lam("p", app("a", app("p", "b"),
                           app("p", "b", I, lam("z", app("b", "z"))),
                           app("p", I, "b"), last)))
                original = lam(xs, body)
                self.assertFalse(named.free(original))
                self.assertIsNone(named.step(original))
                raw = lam("s", app(original, *(app("s", c) for c in markers)))
                self.assertIs(named.compare(app(raw, row), body, 180), True)
                deed = lam("r", app("r", *([K] * arity)))
                self.assertTrue(named.clean(deed))
                self.assertIs(named.compare(app(raw, deed), app(original, *([K] * arity)), 180), True)
