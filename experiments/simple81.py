"""E003. Symbolic lower-order tests for the four b sites in Q008.

Only normalize the finite row substitutions, using inert names for the
reader and rigid last reading. Compare reader calls by the proved
kernels in C198, C199, C202 and C203. This is not a beta-conversion decision procedure.
"""
from __future__ import annotations

from collections import Counter
import importlib.util
from itertools import product
import json
from pathlib import Path
import sys

import point_syntax

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("db", HERE / "beta-eta/check.py")
db = importlib.util.module_from_spec(spec)
spec.loader.exec_module(db)

REFERENCE = (0, 0, 0, 1)
VECTORS = tuple(product(range(3), repeat=4))
A, OMEGA = 0, 1  # free indices outside all local binders
FUEL = 32


def expand(term, depth):
    return db.wrap(depth, db.app(db.shift(term, depth), *reversed(range(depth))))


def bodies(depths, arity=2):
    """De Bruijn bodies, b at 0 and a at arity-1 before local binders."""
    i, j, k, l = depths
    bi, bj, bk, bl = (expand(1, d) for d in (i, j, k, l))  # under u
    left = db.app(arity, 0, bi, (0, bj))
    right = db.app(arity, bk, 0, (0, bl))
    return (db.app(0, (left,), db.wrap(3, db.app(arity+2, 2, 0, 1))),
            db.app(0, (right,), db.wrap(3, db.app(arity+2, 1, 0, 2))))


def normal(term):
    for _ in range(FUEL):
        next_term = db.step(term, eta=False)
        if next_term is None:
            return term
        term = next_term
    raise RuntimeError("UNKNOWN: finite row substitution exhausted its fuel")


def read_calls(pair, order):
    """Apply the *whole* pair to the same row. Keep all local binders."""
    if order not in (0, 1):
        raise ValueError("expected a lower order")
    b = OMEGA if order == 0 else ((OMEGA+1, (0, OMEGA+1)),)
    calls = []
    for side, body in enumerate(pair):
        ((root, first), second) = normal(db.app(db.wrap(2, body), A, b))
        r, t = [(2, 1), (1, 2)][side]
        if root != OMEGA or second != db.wrap(3, db.app(A+3, r, 0, t)):
            raise ValueError("missing rigid root or wrong open symmetry law")
        if order == 0:
            (first,) = first  # u stays bound, hence index 0 is fresh
        (((reader, x), y), z) = first
        if reader != A + (1 - order):
            raise ValueError("unexpected reader")
        calls.append((x, y, z))
    return tuple(calls)


def rigid_bit(calls, p, q):
    """C198. Distinct inner targets use a merger, equal ones use the diagonal."""
    u, b = 0, OMEGA + 1  # under the lambda on u
    entries = [expand(b, n) for n in range(3)]

    def image(term):
        if term == u:
            return q  # G(u) = G(u B_q)
        if term in entries:
            return "ground"
        if isinstance(term, tuple) and len(term) == 2:
            head, arg = term
            if head == u:
                return entries.index(arg)
            if p != q and head in entries and arg == entries[p]:
                return "ground"  # M merges G(B B_p) with G(B)
        raise ValueError("outside the packet calculation of C198")

    def orbit(x, y, z):
        middle = y if p == q else (y, entries[p])
        return Counter(map(image, (x, middle, z)))

    return orbit(*calls[0]) == orbit(*calls[1])


def one_bit(calls, references):
    """C199. Retain the middle field, then identify just one pair of orbits."""
    def orbit(fields):
        return frozenset((fields, fields[::-1]))

    left, right = map(orbit, calls)
    return left == right or {left, right} == set(map(orbit, references))


def direct_bit(calls, chosen_i, chosen_k):
    """C202–203. Compare the histories at the only possible offset."""
    if chosen_i not in (0, 1) or chosen_k not in (0, 1):
        raise ValueError("direct selector expects two binary digits")
    u, b = 0, OMEGA+1  # here the opaque rigid term is D D from C202
    e = expand(b, 1)
    (x, y, z), (w, s, t) = calls
    if (x, z, s, t) != (u, (u, b), u, (u, e)) or y not in (b, e) or w not in (b, e):
        raise ValueError("C202 needs the two inner sites and direct depths at most one")
    middle = ((b, b), e)

    def cell(term):
        return Counter((term, middle, normal((term, b))))

    def advance(term):
        step = normal((term, e))
        # Use the proved unfolding B = B B E E exactly once, in reverse.
        return b if step == (middle, e) else step

    left = (x, normal(((y, b), e)), z)
    right = (w, ((s, b), e), t)
    target = expand(b, chosen_i)
    after = tuple(map(advance, left))
    if chosen_k == 0:
        return (cell(y) == cell(target)
                and Counter(left) == cell(s)
                and Counter(after) == Counter(right))

    def label(refs, data):
        # J identifies one class, the three substitutions of E.
        merged = any(data == Counter(refs[:i] + (e,) + refs[i+1:]) for i in range(3))
        return Counter(refs), None if merged else data

    def refs(name):
        return b, normal(((name, b), e)), normal((name, e))

    def item(name):
        return label(refs(b), cell(name))

    # The two histories begin with one extra cell. A further step
    # on the left supplies G, with one of the three replacements.
    recorded = label(after, Counter((e, after[1], after[2])))
    return (item(y) == item(target)
            and label(refs(y), Counter(left)) == item(s)
            and recorded == label(refs(s), Counter(right))
            and Counter(map(advance, after)) == Counter(map(advance, right)))


def compare(bit, a, b):
    """Record both ways to refute inclusion. A failed test proves no equality."""
    return ("1" if bit(a, a) and not bit(b, a) else "0") + (
        "1" if bit(b, b) and not bit(a, b) else "0")


def report():
    pairs = {d: bodies(d) for d in VECTORS}
    rigid = {d: read_calls(pair, 0) for d, pair in pairs.items()}
    one = {d: read_calls(pair, 1) for d, pair in pairs.items()}

    def zero_read(d, owner):
        return rigid_bit(rigid[d], owner[1], owner[3])

    def one_read(d, owner):
        return one_bit(one[d], one[owner])

    rows = []
    for d, pair in pairs.items():
        if not point_syntax.viable(2, pairs[REFERENCE], pair):
            raise ValueError("unexpected syntax rejection")
        if not zero_read(d, d) or not one_read(d, d):
            raise ValueError("row failed its own positive control")
        zero = compare(zero_read, REFERENCE, d)
        first = compare(one_read, REFERENCE, d)
        direct = "--"  # outside this test's hypotheses
        if (zero, first) == ("00", "00"):
            direct = compare(lambda v, owner: direct_bit(rigid[v], owner[0], owner[2]), REFERENCE, d)
        if "1" in zero + first + direct:
            status = "SEPARATED"
        else:
            status = "IDENTICAL" if d == REFERENCE else "UNKNOWN"
        rows.append(["".join(map(str, d)), zero, first, direct, status])
    return {
        "reference": "0001",
        "columns": ["ijkl", "rigid", "order_one", "direct", "encoded_set_equality_test"],
        "bits": "From left: witness against reference subset, against variant subset. 0 means no witness from this test. -- means outside its scope.",
        "counts": dict(Counter(row[-1] for row in rows)),
        "rows": rows,
    }


def render(data):
    # Keep each case together for direct inspection and small diffs.
    header = json.dumps({k: v for k, v in data.items() if k != "rows"}, indent=2)
    rows = ",\n".join("    " + json.dumps(row) for row in data["rows"])
    return header[:-2] + ',\n  "rows": [\n' + rows + "\n  ]\n}\n"


if __name__ == "__main__":
    data = report()
    result = render(data)
    if sys.argv[1:] == ["--table"]:
        print(result, end="")
    elif sys.argv[1:]:
        raise SystemExit("usage: simple81.py [--table]")
    else:
        expected = HERE.parent / "results/simple81.json"
        if result != expected.read_text():
            raise SystemExit("E003 table changed")
        print(json.dumps({"status": "PASS", "summary": "81 lower-order rows reproduced",
                          "encoded_set_tests": data["counts"]}))
