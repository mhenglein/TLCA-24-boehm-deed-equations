# Review of parameter arguments at a free call

14 December 2026 · [Issue 84](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/84) · base `4e1f667da7566a4ca4cb139578cf94e8e9bbb8b8`

[Approach](../notes/2026-12-14-point-open-fields.md)

## Ordinary proof checks

* C157. An independent derivation with two different
  widths confirmed that counting binders alone misses
  λs.q (ηs). The one-marker argument uses only
  retention of the other names. A separate independent
  read of this version confirmed the marker counts,
  the extra discarded proxy field, normalization of
  the two traversals and the literal match at a join.
  All matched packets have just one w. No assumption
  of disjointness is made for *all* tested calls.
  The switch counterexample from independent review
  shows why an isolated change of just p q can fail.
* C158. Independent review checked the least position
  across all uses of the chosen head. At p as its own
  operand, ηᵏ p gives a permuted expansion of width
  max(i,k). Any required missing variables are local
  and cannot equal a closed literal or a permuted
  expansion on an external head. An actual remaining
  marked prefix, including earlier occurrences in the
  same block, is a rigid filling with an obstructed
  last operand. Erasing the whole prefix first proves
  erasure of just the common field names. The new
  calculation follows C152's proof of condition 2.
  It does not assume that the fields are rigid.
  The conclusion still requires the application proof.
* The C158 main proof reviewed independently had
  SHA-256 `a05ebc2d7e7bb5760f3efc6b5a91bced7dd7b8d89386f067cc44826851ed1f64`.
  Added the reviewer's limit at p (p (ηq)) C and
  checked both C116 width possibilities. A rigid y
  still heads the new application there, so this
  does not give a counterexample to induction.

This is AI review followed by local readback. The
new claims are ordinary arguments. No new Lean or
outside human review is claimed.

## Finite checks

The tests use the independent named β-reducer.
They check the marker normal forms through width
three, with all permutations and both parameter
identifications, plus surrounding free names and
the extra success above. They check forward and
inverse permutations with missing and excess arguments,
the supplied value at a cut and original and raw
wrappers on the indicated tuples at arities two
and three. The C117 decision procedure checks the
separate limit example at N=2,7,17, with both
the old and the proposed replacement value.

| Source | SHA-256 |
|---|---|
| [C157](../research/claims/C157.md) | `71e8e33efa9c1988a29f280e61a6f0ce91629646c449e4e635f9963e013308c1` |
| [C158](../research/claims/C158.md) | `cb9f1c45cec1ba69706bec879549e68d4e7a95ac8bd73560c32e3759b1098066` |
| [Tests](../tests/test_point_open_fields.py) | `62d8cb07d60f1b5fd8111922ad9b40cf7b3b6e59f02251fde0a28e569a311254` |

Python 3.13.13. Ran the five new tests, then
`python3 scripts/research.py build` and
`python3 scripts/check.py --experiments --receipt work/open-fields-research.json`.
Regeneration and gate PASS, 100 tests PASS, E001 and
E002 PASS including expected UNKNOWN. Formal check
NOT RUN for this prose and test change.
