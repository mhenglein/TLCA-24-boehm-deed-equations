# Review of the diagonal test and the guarded candidate

14 December 2026 · [Issue 84](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/84) · base `306f450269b0c1896851ddede77cd7bc48169da5`

Independent AI review checked the ordinary obstruction, including
its two orientations. A separate AI source review checked the
twelve modules and proposed the stronger strict inclusion in
[PointSpill](../formal/FrontierResearch/Hierarchy/PointSpill.lean#L66).
The integrator read back the compiled statements. External human
review remains pending.

| Module | Reviewed SHA-256 |
|---|---|
| [PointPacket](../formal/FrontierResearch/Hierarchy/PointPacket.lean) | `6fc7353b4643c256e1501f089c2ca5711832907f3d8e850d1c18c1a4e173315e` |
| [PointClean](../formal/FrontierResearch/Hierarchy/PointClean.lean) | `5f8835c38438b7a41b971bfba07afb70a43a3d165eda02459fd8aa0c40c20568` |
| [PointClass](../formal/FrontierResearch/Hierarchy/PointClass.lean) | `e3c4b21df27a3f4cc9d90113567182fc83ccc18383b723a9c039f199fdd6babd` |
| [PointBar](../formal/FrontierResearch/Hierarchy/PointBar.lean) | `d13ccab05b621cc57bdbac604759ce4ae69973f2e464238c0a6ea3a60d38cb48` |
| [PointMixed](../formal/FrontierResearch/Hierarchy/PointMixed.lean) | `77e238fe12c8d9256857e733623955cadf8d0607b999b5249d381c6104709e0d` |
| [PointToken](../formal/FrontierResearch/Hierarchy/PointToken.lean) | `a7abbc76fd0617525134bb8320b7ec9b0815f3377b6254cf925a9fd141bd9710` |
| [PointDisplay](../formal/FrontierResearch/Hierarchy/PointDisplay.lean) | `92977fa32dfac35129d1b8846e7f7e59e3720588fcc4620071ee0c42358ab39e` |
| [PointCover](../formal/FrontierResearch/Hierarchy/PointCover.lean) | `def82c8587455bb33a84e34fd37fe8efbc28a0ba6d37b0e9687c98db269fcbf2` |
| [PointReflect](../formal/FrontierResearch/Hierarchy/PointReflect.lean) | `76ef79f5cbefb3271e91b3adc75c8ed66cf78ab255bb1f80a77be560b8b39dd2` |
| [PointAccept](../formal/FrontierResearch/Hierarchy/PointAccept.lean) | `95e01cf019cac09c7853cc12fc55e37b06d73b4b750101907b8b37d971a9023c` |
| [PointObstruct](../formal/FrontierResearch/Hierarchy/PointObstruct.lean) | `f525e03479d390489d157bffb551634e76df92d395684a3678907e30c4b276dc` |
| [PointSpill](../formal/FrontierResearch/Hierarchy/PointSpill.lean) | `a4b20816661cb225609d872140918351157268f7430e840426adb5f62419677e` |

* PointPacket and PointClean count a parallel step with the
  original width. The replacement creates neither lambda nor
  bound sender. The inverse is required only on restored terms.
  PointClass checks both special grammars, including the payment
  rule and the tapes. PointBar uses both a small reading and
  the corresponding restoration assumptions. The restriction
  concerns the concrete term. The represented semantic value
  can be arbitrary subject to the model hypotheses.
* PointMixed checks normality at the full arity n+2, with a
  first name in slot n+1 and b in slot zero. Unused intermediate
  slots are allowed. The equality test at a lambda B uses β
  to contract its expansion. At rigid B a positive bit forces
  the guard and the diagonal instance. Every entry of the
  explicit Slide row satisfies the implication under the two
  normality hypotheses.
* PointToken first cancels the three literal fields. The
  fixed-parameter merger test is used only after that step.
  PointDisplay and PointReflect use a single rank on the left
  for descent. The sum of the four ranks plus three dominates
  both the new application and the constants, even with four
  zero ranks. A comparison against a constant on the right
  child can be reversed before the induction step.
* PointCover accounts for all partial applications as well as
  excess arguments. PointAccept covers any closed Live term
  and any normal form in the parsing lemma. The final theorem
  gives a clean deed at every common positive arity. This also
  verifies [C087](../research/claims/C087.md) with Live.base.
  The dependence of C096 on C087 is illustrative. Its Lean
  proof needs no change. C086 still has exactly its qualified
  independence conclusion.
* PointObstruct and PointSpill verify the dummy-binder
  version and give necessary conditions on each separator
  of the two actual equations. The full witness includes
  Simple, recovery, opposite original bits and a clean deed
  giving the same separation. The strict inclusion follows
  from substituting x B for the diagonal name. No sufficiency
  of the necessary conditions is claimed. The λI corollary
  in [C097](../research/claims/C097.md) is ordinary.

The first standalone build resolved two names in a wider
namespace than the modular build. Qualifying Budget.gate
and Budget.unrestricted fixed those errors. With the strict
inclusion added, the modular and standalone fresh kernel
replays passed on Lean 4.33.1. The inventory has 2,288
declarations across 215 modules. All earlier 2,199 retain
their axiom dependencies. The repository check passed with
50 tests and E001 and E002, including the expected UNKNOWN.
These checks test the listed mathematical statements and
repository consistency. They leave Q008 and the exact
complexity open.
