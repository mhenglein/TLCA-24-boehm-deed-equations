# Reading the fixed-parameter and βη variants

13 December 2026 · [Integration](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/66) · [Original question](../research/problem.md)

The integrator checked both notes against their statements and dependencies.
Two further internal AI readers were assigned one handoff each, read-only.
These checks concern the variants. They do not constitute external peer review.

## Fixed parameters under β

[Issue 61](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/61) · [Source handoff](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/commit/0fe6d04a5cbff9a0e1f5475a7840f6cd6981783c) ·
[Ordinary argument](../notes/open-inputs.md) · [C042](../research/claims/C042.md)

The fixed-parameter reader reconstructed the argument before inspecting
the five modules, their dependencies, fixtures and earlier audit. They
found no blocking mathematical error. They flagged the missing import
and inventory on the source branch. Both are now in the aggregate.

The key check is which variables substitution may replace. An input of
length m in a context of size k has a neutral normal body scoped at m+k.
Only m indices are slots. [Recovers](../formal/FrontierResearch/OpenInputs/Classification.lean#L17)
uses the raw wrapper to leave all other indices free. By [deedIff](../formal/FrontierResearch/Inverse.lean#L117)
an open wrapper is outside the closed deed class. No common fixed-point solution is assumed.

The [relative enumeration](../formal/FrontierResearch/OpenInputs/Relative.lean#L53)
agrees on all arguments in scope k and fails on the new index k. The
[guard](../formal/FrontierResearch/OpenInputs/Guard.lean#L76) uses a free
head, so cancellation really forces the controller to I. The second
reading alone has to be scoped. At k = 0 the guard still needs one
parameter. At positive k the obstruction also covers probes in the old
context. The [fresh test](../formal/FrontierResearch/OpenInputs/Fresh.lean#L41)
chooses its closed factor before both bodies and the context size.

At (0,0) cancellation of neutral heads works even for a divergent
candidate. At (0,1) the two distinct normal forms used for the tail
give empty encoded sets but different original solutions. A gap of at
least two leaves an abstraction on just one side, so every original set
is empty. The unequal positive examples work for every probe. Both orders
are covered. The empty context uses the earlier [C018](../research/claims/C018.md).

The reader asked to separate the two probe domains in the classification
from the stronger obstruction on old names. The claim record now does so.
The [hidden-length lemmas](../formal/FrontierResearch/OpenInputs/Hidden.lean)
check the diagonal and clash. The combination for arbitrary sets of
lengths and the extensions with different substitution quantifiers are
ordinary arguments.

## Closed inputs under βη

[Issue 62](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/62) · [Source handoff](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/commit/a6ecfd2ce1c41fedb5e1ee1c3bec4f2b38306f81) ·
[Ordinary argument](../notes/beta-eta.md) · [C043](../research/claims/C043.md)

The βη reader found no blocking error. They checked the fresh-variable
condition in [Eqv](../formal/FrontierResearch/BetaEta/Variant.lean#L10),
the parallel join and normal-form uniqueness, and the scope of shortening.
The given prefix stays outside the shortening operation. The shared
[marker predicate](../formal/FrontierResearch/Normal.lean#L21) requires
closed, normal and distinct entries, with η freedom or a closed decoder.
[slots](../formal/FrontierResearch/Classification.lean#L10) puts the first
source marker at the largest prefix index.

A β distinction alone would be inadequate. [separatedStates](../formal/FrontierResearch/BetaEta/Variant.lean#L380)
distinguishes states using projections that remain distinct under βη.
[finite](../formal/FrontierResearch/BetaEta/Variant.lean#L535) preserves
both truth and falsity across a finite list. This allows open or
divergent assignments. The probe in [profile](../formal/FrontierResearch/BetaEta/Variant.lean#L573)
may depend on all four bodies and the candidate and may change the first
entry. Consequently [inclusion](../formal/FrontierResearch/BetaEta/Variant.lean#L588)
even transfers at open candidates at equal lengths.

The reader asked for the following distinctions. The claim record now
specifies each one.

- [classification](../formal/FrontierResearch/BetaEta/Variant.lean#L639)
  packages the equivalence for equality recovery. The failure of inclusion
  transfer at unequal lengths follows on paper by orienting the witness.
  Lean counts tail binders, so its actual lengths are m+1 and n+1.
- [test_iff](../formal/FrontierResearch/BetaEta/Variant.lean#L698) compares
  whole encoded sets at one common length. It cannot decide arbitrary
  membership. Recounting after full normalization with only the original
  lengths fixed and the one-variable refinements are ordinary corollaries.
- [fixedFirst](../formal/FrontierResearch/BetaEta/Variant.lean#L785) assumes
  two closed terms that agree at every closed argument but differ under
  βη. Lean does not supply the external existence theorem. Neither the
  classification nor the decision procedure needs this pair.

## Integration checks

The five fixed-parameter modules match the [recorded hashes](../results/open-inputs/lean.json).
The native βη source matches the [extraction hash](../results/beta-eta/lean.json).
The handoff counted lines starting with `theorem` and missed the
annotated [massRen](../formal/FrontierResearch/BetaEta/Variant.lean#L142)
in its source count. The shared audit uses compiled declarations and
includes all 62. See [verification](../results/README.md#two-variants)
for the distinction between original receipts and the joint replay.
