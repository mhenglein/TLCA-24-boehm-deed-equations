# Review of the ground model and recovery with the first reading prescribed

14 December 2026 · [Issue 84](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/84) · local base `2def406231857567aec8a9ef084eca52f99e513c`

An independent AI reader checked the mathematical meaning of the
source and the three ordinary claims. The integrator ran the
proof checks. Human review remains open.

| Module | Reviewed SHA-256 |
|---|---|
| [PointKernel](../formal/FrontierResearch/Hierarchy/PointKernel.lean) | `d9d88d47e9b2ebb1da34d6acf400d4ab2803b1e15f932d9652ab40a35149e247` |
| [PointHistory](../formal/FrontierResearch/Hierarchy/PointHistory.lean) | `4700fcfa172d37fa688a65e879892dd818af0a065de4f5c9296818cedcdd7e6a` |
| [PointModel](../formal/FrontierResearch/Hierarchy/PointModel.lean) | `b6d34701faebe4bb263bd3d32b2355067719019aea9d8046c9c487813a83fa2f` |
| [PointGround](../formal/FrontierResearch/Hierarchy/PointGround.lean) | `f20465d0260dce6dbee00ff44d6b9ecab0e53d04ee342c5781d7d48ff195a64f` |
| [PointGroundReader](../formal/FrontierResearch/Hierarchy/PointGroundReader.lean) | `b97960da934a7c16acd29a0276c09e0e03a526aec7c9d00f8798183c3ae6a3a7` |
| [PointHeight](../formal/FrontierResearch/Hierarchy/PointHeight.lean) | `4d1c976f4c35cb59c1d78a86403112c28270d68b8d89555228f6b4f5e7532445` |
| [PointFixed](../formal/FrontierResearch/Hierarchy/PointFixed.lean) | `4120e13de5647943d11452f068e09640a3598c1a94e188086f6448098e8f1395` |
| [PointSchedule](../formal/FrontierResearch/Hierarchy/PointSchedule.lean) | `acbdcdc0f1cbe03dba1597cd142b2222448c1fad971b45ef8efe2c960878b935` |

## Ground transfer

For [C082](../research/claims/C082.md) the reader checked the
scope of the forms, the literal node term obtained after the
first contraction, disjointness of tags, recursion on the
current syntax rather than sampled equations, and the shift
of weights at the two command transitions. Both branches of
the implication use actual closed assignments, including the
rigid case. The second equation can be arbitrary.

For [C083](../research/claims/C083.md) the support argument
allows descent even if tagging changes to a different member
of a closed class. The original argument then agrees with its
own tagged version. The resulting finite demands give a row
depending on the positive comparison. For a single deed the
stronger listing hypothesis covers even forms with free names.
The ordinary bounded machine uses one success bit for both
emissions. Each true pair has a finite script and a sufficiently
late stage. This supplies the hypothesis without inverting the
emission map or computing proof labels.

## Fixed-first complexity

For [C084](../research/claims/C084.md) review checked the
unbounded case on the first and last markers, the exact prefix
length and the free residual. The first marker is numbered m−1.
No monotonicity or computable bound is assumed. Eventual
injectivity compares the same form at different stages. To
reflect an equality a cofinal set of matching stages suffices.
The positive argument realizes all required rows using actual
closed probes.

The refactoring in PointKernel preserves its previous public
statements. The represented construction produces one program
chosen before the index and independent of arity and markers.
The ordinary hierarchy argument chooses the primitive recursive
matrix for the predicate being reduced. Early stages are bounded
even before the first true witness is tried. The upper bound
includes a successful script for the retained reading within
the existential block. Both implications are checked.

The initial standalone compilation found two meanings for
`reader`. Explicit qualification in PointGround and
PointGroundReader was independently read back. Lean 4.33.1
passed modular and standalone fresh kernel replay on the
corrected sources. All 1,712 earlier entries retained their
axiom dependencies. The audit covers 1,800 declarations in
164 modules.
