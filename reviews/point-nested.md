# Review of the two field tests under an abstraction

14 December 2026 · [Issue 84](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/84) · base `c76a08fd2b5499abb5727c4e8264e4f13e7111ea`

Independent AI review of the proposed argument strengthened the
inner conclusion. A second source reading and the integrator's
readback found no material gap in [C096](../research/claims/C096.md).
Human review remains pending.

| Module | Reviewed SHA-256 |
|---|---|
| [PointExamine](../formal/FrontierResearch/Hierarchy/PointExamine.lean) | `ab68d47b4f974dabc852b5a299cbe6f771994018721a3f754c3dd620097e6143` |
| [PointNesting](../formal/FrontierResearch/Hierarchy/PointNesting.lean) | `177847cc353c082effd2aa7a86bc6b09fa35a3c911e69787464669d6ff6c345c` |
| [PointOuter](../formal/FrontierResearch/Hierarchy/PointOuter.lean) | `8acd2179c92dd0d447d8b7353d779b412575b2817957071a51eeb3fb43d129c7` |
| [PointSelect](../formal/FrontierResearch/Hierarchy/PointSelect.lean) | `ec7e4ce35e943055e91cc80841656d3d2fd39c597b008ae75a7d452f7eed9beb` |
| [PointInner](../formal/FrontierResearch/Hierarchy/PointInner.lean) | `df899a23cd00643b023cf925ebce76a6d69579ff3ccbf34238b2d35cbb231411` |
| [PointHidden](../formal/FrontierResearch/Hierarchy/PointHidden.lean) | `e85e0eae81e338865c960bae3675f386d8768278f9827bc72396cac93001ee73` |
| [PointErase](../formal/FrontierResearch/Hierarchy/PointErase.lean) | `cbc3091ac812181b8d85a0d5cd091f4d816cac4475c775585d92e1cfefd9cb48` |
| [PointDepend](../formal/FrontierResearch/Hierarchy/PointDepend.lean) | `51a6d10abe1917bda3510db3f11ae2979c8f5934ec3c1669ea878ac83d9b072d` |

* PointExamine checks exactly three fields. In a regular call only
  the first field needs a reading. The prescribed comparison is
  invariant under local substitution since the references are
  shifted over those locals. An external reference can contain
  the marked name. No stability under changing the external
  reference is needed.
* PointNesting, PointSelect and PointInner separate the
  β-calculation from the input syntax. The outer data restriction
  concerns k only. The inner one concerns k and y. Both results
  may be used in operator position. The split keeps v (ηv) and
  ηv unchanged, and changes v I. The binder on c is retained
  through that split.
* PointOuter and PointHidden first give alternatives at ηu and
  ηv. In the second test V I is v I up to β and the fresh
  variable s is syntactically distinct. The constancy example
  quantifies over all arguments.
* PointErase lifts a step of the expanded term to the original.
  It preserves the possibility of eliminating a parameter. Its
  exported conclusion gives a convertible smaller-scope term.
  The proof supplies a run to that term. PointDepend substitutes
  arbitrary arguments after eliminating the last parameter of
  one expression. This is consistent with C087 and uses no
  η-conversion.
* The actual Point predicate specializes to Closed and arity
  n+2 with the supplied admissible markers. It uses the full
  Input promise through twoTests and simpleIff. C096 states
  implications for the original identities derived from Point.
  The converse is not established.

Lean 4.33.1 passed the modular and standalone fresh kernel
replays. The audit covers 2,199 declarations in 203 modules.
The previous 2,126 retain their axiom dependencies. The
proposals for longer chains are outside this review.
