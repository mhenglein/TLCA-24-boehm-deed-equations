# Review of continuation patterns

14 December 2026 · [Issue 84](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/84) · base `2cfe64e8d766e9314340b6bc7261dde519009bab`

[Route and alternatives](../notes/2026-12-14-point-callbacks.md)

## Readings

Independent AI readings of the ordinary proofs and
source code, with local verification. No new Lean
check or claim of human review.

* C145. The fresh q has to survive by projecting
  away the final argument. Every q stays in a
  saturated prefix, including after substitution
  inside an inserted argument. The additional
  names in a witness can be closed before the
  next test. The proof takes one nested test for
  the actual subset. Width zero yields F=t with
  no local positions. The fiber description uses
  cancellation on the surviving local, while
  exposing the full width removes any freedom in
  a hidden head of that order.
* C146. One reset per used position and each pair
  of them suffice by uniqueness. After review made
  the cubic syntax estimate explicit. The important
  costs are listing overlaps and using each inner
  equation once in a wrapper. The estimate excludes
  reduction. At λz.z (z I) an inner I by itself
  would be misleading. Use an outermost occurrence
  of the local instead. The comparison with the
  nondisplayed reset arguments needs the arbitrary
  input node kernel. It suffices that the original
  argument on the path cannot be I or L by support.
* C147. Rebuilding can increase the size of the
  second display arbitrarily. Checked the induction
  on the first, including an alternate child literal
  and the time of substitution for the new parameters
  when applying C116. Corrected the direction of the
  references after review. Rows.encoded evaluates
  the raw code and Diagram.codes transfers to the
  normalized bit. No change to either assertion.

## Computation

Run `python3 -m unittest discover -s tests -p test_point_callbacks.py -v`
at the project root. The [procedure](../experiments/point_callbacks.py)
covers membership of the additional groups. It accepts
a comparison operation on displays. The full recursive
grammar is a mathematical extension of C131.

The [tests](../tests/test_point_callbacks.py) compare the
direct display calculation with the actual full subset
equations from C145 on 91 named tuples. This includes
cases with repeated heads, missing or repeated
parameters, mixed assignments and empty binder lists.
Every accepted tuple must pass all its equations.
Rejections require two different completed normal forms
for at least one equation. The implementation uses
the [named reducer](../experiments/open-inputs/check.py)
with a 500-step comparison limit and a 60-step limit
per generated instance. No timeout counted as an answer.
The four initial tests passed with Python 3.13.13. A
fifth test suggested during review also passed, checking
a rebuilt payload equal only by an allowed node crossing.
The code tests finite examples, not the equivalence
on arbitrary divergent terms.

| Source | SHA-256 |
|---|---|
| [C145](../research/claims/C145.md) | `421296a7daa37e1a73e8d034c92808b11ad3baa13878c9c2b03ecb99e00c1a56` |
| [C146](../research/claims/C146.md) | `c62deb0046420b3cfe69b69bad77f2d66eb6742f91cce766c55283b213ebc127` |
| [C147](../research/claims/C147.md) | `18af977445890c8b6185a23cc91722a58040a6f56d59ecb93742a0db9064c187` |
| [point_callbacks.py](../experiments/point_callbacks.py) | `dc78bfdb145f9d9ac4759fccacac088d06671f595cc68e4fbf43709228e567cf` |
| [test_point_callbacks.py](../tests/test_point_callbacks.py) | `855e2af11f88eae166b21a52a8b7230ea0ecdca8eeef95dbfbcc7ee590bd4cb9` |
