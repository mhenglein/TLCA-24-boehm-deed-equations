"""C145–147. Compare the display procedure to literal equations on named terms."""
import importlib.util
from itertools import combinations, product
from pathlib import Path
import sys
import unittest

EXPERIMENTS = Path(__file__).resolve().parents[1] / "experiments"
sys.path.insert(0, str(EXPERIMENTS))
import point_callbacks as cb

_spec = importlib.util.spec_from_file_location("named", EXPERIMENTS / "open-inputs/check.py")
named = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(named)
app, lam, I, K, L = named.app, named.lam, named.I, named.K, named.J


def names(prefix, n):
    return [prefix + str(i) for i in range(n)]


def eta(t, n):
    xs = names("exp", n)
    return lam(xs, app(t, *xs))


def constant(t, n):
    return lam(names("const", n), t)


def equations(patterns, terms):
    """Use every subset and equation 3 of C145, without computing support."""
    positions = []
    heads = {}
    fields = []
    for l, ((h, *lists), t) in enumerate(zip(patterns, terms, strict=True)):
        zs = names("z", len(lists))
        yield t, eta(t, len(lists))
        args = []
        for i, xs in enumerate(lists):
            positions.append((l, i))
            test = zs.copy()
            test[i] = eta(zs[i], len(xs))
            yield t, lam(zs, app(t, *test))
            args.append(constant(zs[i], len(xs)))
        fields.append(lam(zs, app(t, *args)))
        if h not in heads or len(lists) < len(patterns[heads[h]])-1:
            heads[h] = l
    for (h, *lists), f in zip(patterns, fields):
        yield f, eta(fields[heads[h]], len(lists))

    for count in range(len(positions)+1):
        for subset in combinations(positions, count):
            requirements, slots, values = [], {}, {}
            for j, (l, i) in enumerate(subset):
                xs = patterns[l][i+1]
                us = slots[l, i] = names(f"u{j}_", len(xs))
                for x, u in zip(xs, us):
                    if x in values:
                        requirements.append((u, values[x]))
                    values[x] = u
            for l, ((h, *lists), t, f) in enumerate(zip(patterns, terms, fields)):
                if h in values:
                    requirements.append((f, eta(values[h], len(lists))))
                zs = names("z", len(lists))
                args, calls = [], []
                for i, (z, xs) in enumerate(zip(zs, lists)):
                    if (l, i) in slots:
                        args.append(z)
                        calls.append(app(z, *slots[l, i]))
                    else:
                        args.append(constant(z, len(xs)))
                        calls.append(z)
                requirements.append((lam(zs, app(t, *args)), lam(zs, app(f, *calls))))

            def side(bit):
                p = lam(["pair"], app("pair", *(r[bit] for r in requirements)))
                for j, (l, i) in enumerate(subset):
                    us = slots[l, i]
                    args = names(f"a{j}_", len(patterns[l])-1)
                    q = f"q{j}"
                    args[i] = lam(us, app(q, *us, p))
                    p = lam([q, *args[:i], *args[i+1:]], app(terms[l], *args))
                return p

            yield side(0), side(1)


def member(patterns, terms):
    return cb.member(2, patterns, tuple(named.alpha(t, ("b", "a")) for t in terms))


def instantiate(p, values):
    h, *lists = p
    zs = names("call", len(lists))
    args = [app(z, *(values[i] for i in xs)) for z, xs in zip(zs, lists)]
    t = lam(zs, app(values[h], *args))
    for _ in range(60):
        u = named.step(t)
        if u is None:
            return t
        t = u
    raise AssertionError("inconclusive normalization")


class CallbackTests(unittest.TestCase):
    def verify(self, patterns, terms, expected=None):
        result = member(patterns, terms)
        if expected is not None:
            self.assertEqual(result, expected, (patterns, terms))
        for x, y in equations(patterns, terms):
            answer = named.compare(x, y, 500)
            self.assertIsNotNone(answer)
            if not answer:
                self.assertFalse(result, (patterns, terms))
                return
        self.assertTrue(result, (patterns, terms))

    def test_projection_and_scope(self):
        p = ((0, (0,)),)
        for arg in ("a", "b", I, K, L, lam("x", app("x", "x"))):
            self.verify(p, (instantiate(p[0], [arg]),), True)
        for t in (I, lam("zw", app("z", "w")), lam("z", app("z", app("z", I))),
                  lam("z", app("b", app("z", "a"))), lam("z", app("z", K))):
            self.verify(p, (t,), False)
        # The two positions agree separately, but the shared argument must match.
        p = ((0, (1,)), (2, (1,)))
        for x, y in product(("a", "b", I, K), repeat=2):
            self.verify(p, (lam("z", app("z", x)), lam("z", app("z", y))), x == y)

    def test_sharing(self):
        patterns = [((0, (0, 1), (1,)), (1, (0,))),
                    ((1, (0,)), (0,), (1, (0, 0), (1,)))]
        for ps in patterns:
            for vs in product(("b", I, K, L), repeat=2):
                self.verify(ps, tuple(instantiate(p, vs) for p in ps), True)
            for u, v in product(("a", "b", I, K), repeat=2):
                ts = [instantiate(p, (u, "a")) for p in ps]
                ts[-1] = instantiate(ps[-1], (v, "b"))
                self.verify(ps, tuple(ts))

    def test_display(self):
        # Payload under a lambda with one surrounding binder. An ordinary
        # atom, a node and an outside local can each serve as its reading.
        p = ((0, (0,)),)
        bound = ("bound0",)
        for v in (("head0",), ("head1", bound, bound), bound):
            inside = cb.syntax._shift(v, 1)
            t = ("lambda", ("app", inside, ("app", bound, inside)))
            self.assertTrue(cb.match(p, (t,)))
        # A callback in the child of a node survives. The head is hidden.
        t = ("lambda", ("head1", ("app", bound, ("head0",)), bound))
        self.assertFalse(cb.match(((0, (1,)),), (t,)))
        t = ("lambda", ("head1", ("app", bound, ("head0",)), ("head0",)))
        self.assertTrue(cb.match(((0, (1,)),), (t,)))

    def test_crossing(self):
        # Distinct displayed arguments can agree under the node kernel.
        p = ((0, (0,)),)
        b = ("bound0",)
        ident = ("lambda", b)
        other = ("lambda", ident)
        data = ("head0",)
        x, y = (("head1", data, a) for a in (ident, other))
        t = ("lambda", ("app", x, ("app", b, y)))

        def canon(u):
            if u == y:
                return x
            return (u[0], *map(canon, u[1:]))

        self.assertFalse(cb.match(p, (t,)))
        self.assertTrue(cb.match(p, (t,), lambda s, r: canon(s) == canon(r)))

    def test_promises(self):
        for ps in ((), ((),), ((True,),), ((0, ()),), ((0, (1, -1)),)):
            with self.assertRaises(ValueError):
                member(ps, ("a",))
        for ts in ((2,), (0, 0), (((0,), 0),)):
            with self.assertRaises(ValueError):
                cb.member(2, ((0,),), ts)
