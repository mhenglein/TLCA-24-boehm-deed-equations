# Review of the open merger and the universal switch reader

14 December 2026 · [Issue 84](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/84) · base `34615f99802183fc873436a24eefafac751c6044`

[Investigation and finite ranges](../notes/2026-12-14-point-countable.md)

Independent AI readings of the proofs and implementations
and an integration review found no unresolved defect.
Outside mathematical review is pending.

## Formal statements

C119 has separate quantifiers for the closed merger, the
two closed existential-test operators, and the represented
template application. The first two have no closedness,
normalization or realizability assumption on their arguments.
Checked that the applied Scott numeral gets no extra identity.
Only calls to the compiled decoder have that extra argument.
The syntax streams in the template theorem require
`Program.Maps`, and receive one common substitution value
for all free indices.

The two additional stream fields move independently, with
their β-classes recorded in each weighted call. Cancellation
of the fee uses only agreement on the edges. The reflection
argument closes under equivalence, without a congruence rule.
At the two stars, rigid cancellation and injectivity of the
numerals exclude accidental meetings. Where the streams
are disjoint, membership on just the first side separates
the two centre classes.

With Lean 4.33.1 and one thread, `lake build`,
`lake env lean AxiomAudit.lean`,
`python3 ../scripts/check_formal.py` and
`python3 ../scripts/standalone.py --check` passed in
`formal`. All 2,487 existing axiom sets are unchanged.
The 50 additional entries bring the inventory to 2,537
declarations across 242 modules. Both fresh kernel replays
passed. No project axioms were added.

| Source | SHA-256 |
|---|---|
| [PointParam](../formal/FrontierResearch/Hierarchy/PointParam.lean) | `87ea14293c21a4f3fc934187c006b5960b323b5aa8c1d658bd50e7220217f775` |
| [PointBalance](../formal/FrontierResearch/Hierarchy/PointBalance.lean) | `361e625bcfc45b6fed197f4a390b2ff0127ad01c7ef24fad5d6456b29ed20946` |
| [PointEquate](../formal/FrontierResearch/Hierarchy/PointEquate.lean) | `4338e16cfe176f948bac6955bc6cd005407d966b685a329da61d042a2d60ffa9` |
| [PointIndices](../formal/FrontierResearch/Hierarchy/PointIndices.lean) | `77e45eba5100cdd52dbe4c7511c948f2c8eac672a5b90742d7ed66cbc0b957fa` |
| [PointChoice](../formal/FrontierResearch/Hierarchy/PointChoice.lean) | `3521b4e8ada3082f19ca15b7efc160c92bfce6f644ddb32fa5e469a50fb0109d` |
| [PointCountable](../formal/FrontierResearch/Hierarchy/PointCountable.lean) | `8c1da99bd626e26b38dc093d2502d9bf21a9f36625d2194d160cca7850993e01` |

## Ordinary steps

**C119–C120.** Compiling a computably enumerable family
uses bounded stages for the syntax and a separate evaluation
on the parameters. Quotations of the parameters are never
needed. Free widths only increase, so exact widths can
still be reached after enlarging limits. The induction
decreases on one display and every successful derivation
uses finitely many premises. The order convention in the
empty system is explicit.

**C121.** Reconstruction prevents a projection from accepting
a malformed tuple. Display equality preserves the free names
of each display. This justifies removing the selector
binder in the reconstruction. Checked partial applications
and the extra wrapper for neutral roots, as well as both
directions of inclusion. After review we added the
unary version using the first data field. A separate
reading confirmed it.

**C122.** The literal numeral test is unique. No
alternative depends on an answer about W. Each actual
membership witness and the negative control are βη-normal
even after prefix closure at arity one. The negative control
is needed to apply the one-bit argument there. The staged
lower bound through each finite prefix of searches was
suggested in review. The generated set is full in the
positive case and finite in the negative case, as required.
For the version with fixed infinite V it is V or finite.

**Computation.** Static review checked shifts, order and
literal tests, and the correspondence with the written
construction. All four Python tests passed with Python
3.13.13. The finite cases check syntactic translations,
the specialized rule and the realized predicates. They
do not implement a decision procedure on unbounded
enumerations or prove the ordinary theorems.

| Source | SHA-256 |
|---|---|
| [C119](../research/claims/C119.md) | `e9cddcdee6b06d72b00185e37e4db5be7c2240f655026a466e9aef3db8f90a02` |
| [C120](../research/claims/C120.md) | `9d4cc692b4a9c90a2294c15dcc4f9b90c302407ef96b7dbbbac882d796bd21bd` |
| [C121](../research/claims/C121.md) | `6909aea9f56af15f96731983684f51dc48e8ce1ce670274d03ca0811e47c726e` |
| [C122](../research/claims/C122.md) | `b62775db75345ecbc1ad1b72eeeaf6fa24745b9f688d1394ef8ba24718b2ac42` |
| [Translation and requirements](../experiments/point_countable.py) | `bfae75cf6057d47209702d0761d05d3f2e12a2d4e491d1f6fba2de8cedda1aa3` |
| [Tests](../tests/test_point_countable.py) | `5d5d3c5c54f08739774d8ce0dad63bb1314727249351f222f8f063df2eb7fa2d` |
