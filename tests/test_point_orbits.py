"""Deterministic finite checks for C187–196."""
import importlib.util
from itertools import permutations, product
from pathlib import Path
import unittest


def components(items, pairs):
    root = {x: x for x in items}
    for x, y in pairs:
        a, b = root[x], root[y]
        if a != b:
            root = {k: a if v == b else v for k, v in root.items()}
    return root


def compose(g, h):
    return tuple(g[i] for i in h)


def perm(g, x):
    return tuple(x[g.index(i)] for i in range(len(g)))


def regular(table, group):
    return min(tuple(table[compose(h, g)] for h in group) for g in group)


def ends(z):
    a, b, c = z
    return [(z + (a,), (b, a, c, a)), (z + (c,), (a, c, b, c))]


def orbit_table(x, states, group):
    out = {}
    for g in group:
        d = perm(g, x[:3])
        edges = [edge for h in group for edge in ends(perm(h, d))]
        out[g] = (d, components(states, edges)[x])
    return out


def words(bound):
    return ["".join(w) for n in range(bound + 1) for w in product("ab", repeat=n)]


def word_graph(pairs, bound):
    pool = words(bound)
    return components(pool, ((l+w, r+w) for l, r in pairs for w in pool
                             if max(len(l), len(r)) + len(w) <= bound))


def trie_states(pairs, queries):
    # Close the finite partial table under deterministic transitions.
    prefixes = {w[:i] for lr in pairs for w in lr for i in range(len(w)+1)}
    prefixes.add("")
    values = components(prefixes, pairs)
    while True:
        seen = {}
        changes = []
        for p in sorted(prefixes - {""}):
            key = (values[p[:-1]], p[-1])
            if key in seen and values[seen[key]] != values[p]:
                changes.append((seen[key], p))
            seen[key] = p
        if not changes:
            break
        values = components(prefixes, [*values.items(), *changes])

    def read(w):
        state = values[""]
        for a in w:
            if (state, a) in seen:
                state = values[seen[state, a]]
            else:
                state = (state, a)
        return state
    return {w: read(w) for w in queries}


class Orbits(unittest.TestCase):
    def test_conditional_orbit_kernel(self):
        states = list(product(range(3), repeat=4))
        group = list(permutations(range(3)))
        direct = components(states, (edge for z in product(range(3), repeat=3)
                                     for edge in ends(z)))
        quotient = {x: regular(orbit_table(x, states, group), group) for x in states}
        for x, y in product(states, repeat=2):
            self.assertEqual(direct[x] == direct[y], quotient[x] == quotient[y])
        self.assertNotEqual(quotient[0, 1, 0, 2], quotient[1, 0, 0, 2])

    def test_word_states(self):
        pool = words(4)
        for edges in ([], [("", "ab")], [("a", "bb"), ("b", "a")],
                      [("ab", "b"), ("aa", "ab"), ("ba", "a")],
                      [("ba", "b"), ("a", "baa"), ("a", "b")]):
            actual = trie_states(edges, pool)
            direct = word_graph(edges, 7)
            for x, y in product(pool, repeat=2):
                self.assertEqual(direct[x] == direct[y], actual[x] == actual[y])

    def test_stabilizer_repetitions(self):
        group = list(permutations(range(5)))
        subgroup = [h for h in group if h[0] == 0]
        reps = [next(g for g in group if g[j] == 0) for j in range(5)]
        alpha = (0, 1, 2, 2, 1)

        def labels(pattern):
            table = {g: perm(g, pattern) for g in group}
            return [regular({h: table[compose(h, r)] for h in subgroup}, subgroup)
                    for r in reps]

        baseline = labels(alpha)
        for pi in group:
            other = labels(perm(pi, alpha))
            for j in range(5):
                self.assertEqual(other[pi[j]], baseline[j])
                for k in range(5):
                    self.assertEqual(other[pi[j]] == baseline[k], alpha[j] == alpha[k])

    def test_arity_and_eta(self):
        path = Path(__file__).resolve().parents[1] / "experiments/open-inputs/check.py"
        spec = importlib.util.spec_from_file_location("named", path)
        n = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(n)
        a, lam = n.app, n.lam
        row = (n.K, n.I)
        deed = lam("p", a("p", *row, n.I))
        for packed in (False, True):
            for right in (False, True):
                v = lam("w", a("v", "w")) if right else "v"
                first = (*("vu" if right else "uv"), a("u", v))
                second = "tsr" if right else "rst"

                def call(xs):
                    return a("a", lam("j", a("j", *xs))) if packed else a("a", *xs)

                body = a("b", lam("uv", call(first)), lam("rts", call(second)))
                t = lam("ab", body)
                self.assertFalse(n.free(t))
                self.assertIsNone(n.step(t))
                self.assertEqual(n.clean(t), not right)
                self.assertTrue(n.clean(lam("rts", call(second))))
                # The raw wrapper permits the single internal eta redex.
                code = lam("h", a(t, *(a("h", c) for c in n.markers[:2])))
                self.assertTrue(n.compare(a(code, deed), a(t, *row), 100))

    def test_subtract_walk_minimum(self):
        # Symbols at vertices are independent except for the equalities
        # (2) forced by each step. Use a sequence differing from the cycle
        # beyond the first return, and the 3-cycle substitute.
        cycle = (0, 1, 2)
        rho = cycle * 6
        actual = cycle + (2, 1, 0, 0, 2, 1, 2, 0, 0, 1, 2, 2)
        vertices = range(6)
        omitted_minimum_matters = False
        for steps in product(range(-2, 3), repeat=5):
            heights = [0]
            for delta in steps:
                heights.append(heights[-1] + delta)
            heights = [h - min(heights) + 5 for h in heights]
            pairs = []
            for i, delta in enumerate(steps):
                u, v = (i, i+1) if delta <= 0 else (i+1, i)
                d = abs(delta)
                # Preceding 2-window is (1,2).
                prior = (1, 2) + actual
                for j in range(len(actual)):
                    pairs.append(((u, actual[j]), (v, prior[2+j-d])))
            ref = components(product(vertices, range(3)), pairs)
            for i in (0, 5):
                for j in range(heights[i]):
                    ok = ref[i, actual[j]] == ref[i, rho[j]]
                    if j < heights[i] - min(heights):
                        self.assertTrue(ok)
                    elif not ok:
                        omitted_minimum_matters = True
        self.assertTrue(omitted_minimum_matters)


if __name__ == "__main__":
    unittest.main()
