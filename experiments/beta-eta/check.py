"""Small, independent de Bruijn reduction checks for issue 62. No random input."""
from __future__ import annotations

import json
import sys

FUEL = 40
MAX_LENGTH = 5
# A variable is an index. A one-tuple is a lambda, a two-tuple an application.
I = (0,)
K = ((1,),)
J = ((0,),)
DELTA = ((0, 0),)
OMEGA = (DELTA, DELTA)
X = (((1, 1),),)


def app(f, *args):
    for a in args:
        f = (f, a)
    return f


def wrap(n, t):
    for _ in range(n):
        t = (t,)
    return t


def shift(t, delta=1, depth=0):
    if isinstance(t, int):
        return t if t < depth else t + delta
    if len(t) == 1:
        return (shift(t[0], delta, depth + 1),)
    return tuple(shift(x, delta, depth) for x in t)


def occurs(t, i):
    if isinstance(t, int):
        return t == i
    if len(t) == 1:
        return occurs(t[0], i + 1)
    return any(occurs(x, i) for x in t)


def plug(t, a, depth=0):
    if isinstance(t, int):
        if t == depth:
            return shift(a, depth)
        return t if t < depth else t - 1
    if len(t) == 1:
        return (plug(t[0], a, depth + 1),)
    return tuple(plug(x, a, depth) for x in t)


def step(t, eta):
    if isinstance(t, int):
        return None
    if len(t) == 1:
        b = t[0]
        if (eta and isinstance(b, tuple) and len(b) == 2 and b[1] == 0
                and not occurs(b[0], 0)):
            return shift(b[0], -1)
        u = step(b, eta)
        return None if u is None else (u,)
    f, a = t
    if isinstance(f, tuple) and len(f) == 1:
        return plug(f[0], a)
    u = step(f, eta)
    if u is not None and u != f:
        return (u, a)
    # A head self-loop (e.g. Ω) need not prevent a join in its argument.
    # Retain the loop if the argument has no step. Never call this normal.
    arg = step(a, eta)
    if arg is not None:
        return (f, arg)
    return None if u is None else t


def path(t, eta):
    seen = {t}
    for _ in range(FUEL):
        t = step(t, eta)
        if t is None:
            return seen, True
        if t in seen:
            return seen, False
        seen.add(t)
    return seen, False


def compare(p, q, eta=True):
    left, n = path(p, eta)
    right, m = path(q, eta)
    if left & right:
        return "JOIN"
    return "DISTINCT_NORMAL_FORMS" if n and m else "UNKNOWN"


def code(t, k, markers):
    return (app(shift(t), *((0, c) for c in markers[:k])),)


def table(*entries):
    return (app(0, *(shift(t) for t in entries)),)


def guard(t, d):
    if isinstance(t, int):
        return t
    if len(t) == 1:
        return (guard(t[0], shift(d)),)
    return app(d, guard(t[0], d), app(d, guard(t[1], d)))


def c017(h, expanded=False):
    # λab.b (pack (a J)) C(I,a J) C(h,b) with an optional η expansion.
    d, z = (1, K), (1, J)
    packed = table(I, z)
    arg = ((1, 0),) if expanded else 0
    return wrap(2, app(0, packed, app(d, guard(I, d), z), app(d, guard(h, d), arg)))


def pad(t, old, new):
    # Expand the boundary of the prefix, keeping its previous variables free there.
    for _ in range(old):
        t = t[0]
    d = new - old
    return wrap(new, app(shift(t, d), *reversed(range(d))))


def main():
    results = {}
    def expect(name, p, q, want="JOIN", eta=True):
        answer = compare(p, q, eta)
        if answer == "UNKNOWN" and want != answer:
            print(json.dumps(dict(status="UNKNOWN", summary=name, fuel=FUEL)))
            raise SystemExit(2)
        if answer != want:
            raise AssertionError((name, want, answer))
        results[name] = answer

    no = "DISTINCT_NORMAL_FORMS"
    markers = (K, J)
    # η freshness, substitution below a binder, β-only and divergent controls.
    expect("eta-boundary", I, wrap(2, (1, 0)))
    expect("beta-boundary", I, wrap(2, (1, 0)), no, eta=False)
    expect("eta-side-condition", DELTA, I, no)
    expect("capture", app(K, 0), (1,))
    expect("open-eta", ((1, 0),), 0)
    expect("divergent-eta", ((OMEGA, 0),), OMEGA)
    expect("no-termination-inference", OMEGA, I, "UNKNOWN")
    expect("divergent-erased", app(K, I, OMEGA), I)
    expect("divergent-self", app(DELTA, DELTA), OMEGA)
    for key, h in [("identity", I), ("self-application", OMEGA)]:
        a, b = c017(h), c017(h, True)
        expect("one-redex-beta-" + key, a, b, no, eta=False)
        expect("one-redex-eta-" + key, a, b)
        expect("one-redex-code-" + key, code(a, 2, markers), code(b, 2, markers))
    # A closed last projection erases the alleged equality guard on a.
    # Here a K = K, h = I or K. This probes the purported cancellation alone.
    projection = wrap(3, 0)
    a = (K,)
    expect("driver-fails", app(a, K), I, no)
    expect("guard-erased", app(projection, a, I, I), app(projection, table(I, I), I, I))
    expect("different-programs", app(c017(I), a, projection), app(c017(K), a, projection), no)
    expect("arity-sensitive-code", code(I, 1, markers),
           code(wrap(2, (1, 0)), 2, markers), no)
    expect("marker-collision", app(table(K, J), I), app(table(K, J), wrap(2, (1, 0))))
    # Binary generic observation and a closed one. Substitution includes an open variable.
    for label, t in [("closed", J), ("open", 0), ("divergent", OMEGA)]:
        s = table(I, t)
        expect(label + "-first", app(s, K), I)
        expect(label + "-second", app(s, J), t)
        expect(label + "-code", app(code(wrap(2, (0, 1)), 2, markers), s), app(t, I))

    # Syntactic arities vs counting after full η contraction.
    markers = tuple(wrap(MAX_LENGTH, i) for i in reversed(range(MAX_LENGTH)))
    def first(k):
        return wrap(k, k - 1)
    def dup(k):
        return wrap(k, (k - 1, k - 1))

    for m in range(1, MAX_LENGTH + 1):
        expect(f"read-{m}", app(table(*markers), markers[m-1]), markers[m-1])
        for n in range(1, MAX_LENGTH + 1):
            for f in [first, dup]:
                expect(f"code-{f.__name__}-{m}-{n}", code(f(m), m, markers),
                       code(f(n), n, markers))
            expect(f"original-first-{m}-{n}", app(first(m), X), app(first(n), X),
                   "JOIN" if m == n else no)
            expect(f"original-dup-{m}-{n}", app(dup(m), X), app(dup(n), X))
            if m < n:
                expect(f"pad-{m}-{n}", pad(first(m), m, n), first(m))
                expect(f"pad-code-{m}-{n}", code(pad(first(m), m, n), n, markers),
                       code(first(m), m, markers), no)
    print(json.dumps(dict(status="PASS", summary="All expected outcomes including UNKNOWN matched",
                          python=sys.version.split()[0], fuel=FUEL, max_length=MAX_LENGTH,
                          counts={v: list(results.values()).count(v) for v in set(results.values())},
                          controls={k: v for k, v in results.items()
                                    if k.startswith(("one-redex", "guard-", "driver-", "different-",
                                                     "no-termination", "divergent-", "arity-sensitive"))}),
                     sort_keys=True))


if __name__ == "__main__":
    main()
