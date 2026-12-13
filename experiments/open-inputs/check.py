#!/usr/bin/env python3
"""Small named-syntax checks for issue 61, independent of the Lean terms.

Terms are names, pairs for application, or triples for abstraction.
Only distinct completed beta normal forms justify a negative result.
"""
import argparse
import hashlib
import json
from pathlib import Path


def app(f, *args):
    for x in args:
        f = (f, x)
    return f


def lam(names, body):
    for x in reversed(names):
        body = ("lambda", x, body)
    return body


def free(t):
    if isinstance(t, str):
        return {t}
    if len(t) == 2:
        return free(t[0]) | free(t[1])
    return free(t[2]) - {t[1]}


def subst(t, x, u):
    if isinstance(t, str):
        return u if x == t else t
    if len(t) == 2:
        return tuple(subst(v, x, u) for v in t)
    _, y, b = t
    if x == y or x not in free(b):
        return t
    if y in free(u):
        z = y + "'"
        while z in free(b) | free(u) | {x}:
            z += "'"
        y, b = z, subst(b, y, z)
    return lam([y], subst(b, x, u))


def step(t):
    if isinstance(t, str):
        return None
    if len(t) == 3:
        r = step(t[2])
        return None if r is None else lam([t[1]], r)
    f, a = t
    if isinstance(f, tuple) and len(f) == 3:
        return subst(f[2], f[1], a)
    r = step(f)
    if r is not None:
        return app(r, a)
    r = step(a)
    return None if r is None else app(f, r)


def alpha(t, scope=()):
    if isinstance(t, str):
        return scope.index(t) if t in scope else t
    if len(t) == 2:
        return tuple(alpha(v, scope) for v in t)
    return (alpha(t[2], (t[1],) + scope),)


def compare(l, r, limit):
    for i in range(limit + 1):
        if alpha(l) == alpha(r):
            return True
        left, right = step(l), step(r)
        if left is None and right is None:
            return False
        if i == limit:
            return None
        l = l if left is None else left
        r = r if right is None else right


def clean(t):
    if isinstance(t, str):
        return True
    if len(t) == 2:
        return all(map(clean, t))
    _, x, b = t
    eta = isinstance(b, tuple) and len(b) == 2 and b[1] == x and x not in free(b[0])
    return not eta and clean(b)


I, K, J = lam("u", "u"), lam("uv", "u"), lam("uv", "v")
# One physical sequence. Each is a projection in the same three-slot list.
markers = [lam("uvw", i) for i in "uvw"]


def code(t):
    p, m = t, 0
    while isinstance(p, tuple) and len(p) == 3:
        p, m = p[2], m + 1
    if m > len(markers) or "s" in free(t) or step(t) is not None or not clean(t):
        raise ValueError("invalid test input")
    return lam("s", app(t, *(app("s", c) for c in markers[:m])))


def freeze(t):
    if isinstance(t, str):
        return t
    if len(t) == 3:
        if t[1] == "x":
            raise ValueError("test program binds the guard")
        return lam([t[1]], freeze(t[2]))
    return app("x", freeze(t[0]), app("x", freeze(t[1])))


def cases():
    yield "capture", app(lam("xy", "x"), "y"), lam("w", "y"), True
    yield "no eta", "a", lam("z", app("a", "z")), False
    yield "projection order", app(markers[1], K, I, J), I, True
    a, ai = "a", app("a", I)
    for t in (I, K):
        u = lam("x", app(a, t))
        for probe in (I, K, lam("z", J), "b"):
            yield "zero-one", app(code(a), probe), app(code(u), probe), False
            yield "one-zero", app(code(u), probe), app(code(a), probe), False
        for x, expected in ((I, t == I), (K, t == K), (J, False), (app(I, I), t == I)):
            yield "zero-one original", app(a, x), app(u, x), expected
            yield "one-zero original", app(u, x), app(a, x), expected
    for x in (I, K, J):
        for t in (a, ai):
            yield "zero-zero", app(code(a), x), app(code(t), x), t == a
            yield "zero-zero original", app(a, x), app(t, x), t == a
        for prefix in ("xy", "xyz"):
            g = lam(prefix, a)
            yield "hidden codes", code(a), code(g), True
            yield "gap", app(a, x), app(g, x), False
            yield "reverse gap", app(g, x), app(a, x), False
    # A closing substitution can change a rigid head into a lambda.
    y = lam("w", I)
    yield "fixed gap", app(a, y), app(lam("xy", a), y), False
    yield "instantiated gap", app(I, y), app(subst(lam("xy", a), a, I), y), True
    # Under each closing substitution the encoded comparisons reverse.
    for value in (I, K, J):
        for probe in (I, K):
            for left, right in ((a, lam("x", ai)), (ai, lam("x", a))):
                yield "indexed", app(subst(code(left), a, value), probe), app(
                    subst(code(right), a, value), probe), value == I
    yield "reverse original", app(ai, I), app(lam("x", a), I), False
    for d in ("x", "xy", "xyz"):
        for e in ("x", "xy", "xyz"):
            if d == e:
                continue
            u = lam("uv", app("u", "u"))
            for body in ("x", app("x", "x")):
                f, g = lam(d, body), lam(e, body)
                yield "unequal codes", code(f), code(g), True
                # X X unfolds once per extra lambda. Compare at a common reduct.
                left, right = app(f, u), app(g, u)
                if body != "x":
                    left, right = step(left), step(right)
                    for _ in range(abs(len(d) - len(e))):
                        if len(d) < len(e):
                            left = step(left)
                        else:
                            right = step(right)
                yield "unequal originals", left, right, body != "x"
    # A finite substitute for the hard programs, agreeing on lambdas only.
    # This checks guard plumbing. It does not check C006 on all arguments.
    expand = lam("uv", app("u", "v"))
    def guarded(z, t):
        return lam("xy", app(a, z, app("x", freeze(t), "y")))
    p, q, r = (guarded("x", I), guarded(I, I), guarded(I, expand))
    for x in (I, K):
        for b in (I, K, J, "a", "b"):
            table = lam("s", app("s", x, b, I))
            yield "guard first", app(code(p), table), app(code(q), table), x == I
            yield "guard last", app(code(p), table), app(code(r), table), x == I and not free(b)
        yield "original first", app(p, x), app(q, x), x == I
        yield "original last", app(p, x), app(r, x), False
        # Package the second and third slots using one free occurrence.
        u = lam("zs", app("s", x, app("z", K), app("z", J)))
        for t, expected in ((q, x == I), (r, False)):
            tail = app(u, "b")
            yield "fresh", app(code(p), tail), app(code(t), tail), expected
    f, g = lam("xy", app(a, "y", I)), lam("xy", app(a, a, I))
    for b in ("a", "b"):
        probe = lam("s", app("s", I, b, K))
        yield "name collision", app(code(f), probe), app(code(g), probe), b == a
    triple = lam("xyz", app(a, "x", "y", "z", I))
    swapped = lam("xyz", app(a, "x", "z", "y", I))
    for tail in ((K, J), (K, K)):
        probe = app(lam("bs", app("s", I, *(app("b", i) for i in tail))), "u")
        yield "tail projections", app(code(triple), probe), app(code(swapped), probe), tail[0] == tail[1]
    # The reduction to membership at a single constant probe.
    programs = [(I, True), (K, False), (app(I, I), True),
                (app(lam("u", I), app(a, K)), True), (app(a, K), False)]
    for left in ("", "x", "xy", "xyz"):
        for right in ("x", "xy", "xyz"):
            f = lam(left, app(a, I, I))
            for program, is_identity in programs:
                g = lam(right, app(a, "x", app("x", freeze(program))))
                for x in (I, K):
                    probe = lam("z", x)
                    yield "fixed probe", app(code(f), probe), app(code(g), probe), is_identity and x == I


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--limit", type=int, default=80)
    args = parser.parse_args()
    if args.limit < 0:
        parser.error("limit must be nonnegative")
    counts = {"positive": 0, "negative": 0, "unknown": 0}
    failed = []
    for i, (name, left, right, expected) in enumerate(cases()):
        answer = compare(left, right, args.limit)
        if answer is None:
            counts["unknown"] += 1
        elif answer != expected:
            failed.append([i, name])
        else:
            counts["positive" if expected else "negative"] += 1
    status = "FAIL" if failed else "UNKNOWN" if counts["unknown"] else "PASS"
    print(json.dumps(dict(status=status, summary="Named beta reduction on small fixtures",
                          limit_per_side=args.limit, **counts, failed=failed,
                          source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())))
    return int(bool(failed))


if __name__ == "__main__":
    raise SystemExit(main())
