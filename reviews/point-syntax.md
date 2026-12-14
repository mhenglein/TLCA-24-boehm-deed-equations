# Review of the test at the root arities

14 December 2026 · [Issue 84](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/84) · base `dda297c001881a1a4b7a307abafcfcb35c2cb41c`

Two independent AI readings and the integrator's checks addressed
[C094](../research/claims/C094.md) and [C095](../research/claims/C095.md).
These are ordinary proofs. No new Lean claim is made here. Human
review remains pending.

* The expanded syntax retains every lambda binder and each extra
  application. The ground sides have no free local indices, so a
  rule step under a binder needs no lifting. Computing the lexical
  comparison on the finite alphabet from the inputs suffices.
  The reference implementation checks both roots are neutral for
  the input promise. The mathematical implication covers normal
  conclusions without that restriction.
* In the construction a vertex is a tag with exactly its required
  fields, including a possible zero. A tag is never a term of the
  ordinary reading grammar. The final G field repeats a label.
  The copies may reduce independently. Changing the centre uses
  equality of labels in the forward direction only. Reading equal
  nodes need not give equality of their argument classes. Rechecked
  the opening of each protected command against PointWindow, and
  the restoration hypothesis against [C025](../research/claims/C025.md).
* The weight argument uses both inequalities before ruling out
  rewrites inside arguments. A newly introduced last local cannot
  belong to a match of a closed ground side. Repeated reductions
  at a single head are permitted. In the distinct-head case one
  change of head leaves the new side irreducible. Once profiles
  agree, the larger of two distinct sides must reduce and each
  smaller side is irreducible for the common larger side.
* The restricted implications alone do not imply synchronized
  reflexivity. The [failed tests](../notes/2026-12-14-point-syntax.md#failed-strengthening-and-repair)
  were retained and the condition was checked separately.

The bounded comparisons use the independent named reducer and
ungrouped subterm saturation. These checks depend on the chosen
profiles and cannot establish completeness over all assignments.
The shape test for [C068](../research/claims/C068.md) does not
try to run the unbounded computation. No statement of C092 or
C093 was changed.

## Checks on the revised argument

A follow-up independent reading checked the minimum recursion,
the extra permissible profiles and the special cases. At r<s
the required width is at least s, and matching the leading
lambdas requires a−r=b−s. The height still decreases when
comparing a newly supplied local with an old child. The condition
`min(extras) == 0` ensures that both roots are saturated and at
least one is exact. The coordinatewise minimum at the two
one-head profiles is zero. This justifies the direct literal
comparison in `viable` for different heads.

| File | SHA-256 |
|---|---|
| [C094](../research/claims/C094.md) | `58c10c0fbea2f3589d270956cfd1583ad18135791efbb7f331a04cb494789c12` |
| [C095](../research/claims/C095.md) | `b0517b581acaabf566ce618674c3ca142e8205acc9b56b7c493de780abcae2fd` |
| [Procedure](../experiments/point_syntax.py) | `8784e0256dd221c9fdc4a77e2882d56282461364a465f0050b94890fe6e5f525` |
| [Checks](../tests/test_point_syntax.py) | `3c47a03b988d452019c975879a05f2138a44f720295335b84c131ef8f3c06130` |

The integrator ran the five direct unit tests and
`python3 scripts/check.py --experiments` with Python 3.13.13.
All 50 repository tests and both experiment expectations passed.
The diagnostic UNKNOWN remains inconclusive. Formal replay was
not run for this change. No Lean files changed.
