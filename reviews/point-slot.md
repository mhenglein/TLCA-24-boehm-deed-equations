# Review of the sampled quotient and first reading

14 December 2026 · [Issue 84](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/84) · [C070](../research/claims/C070.md) · [C071](../research/claims/C071.md)

An independent AI reader reviewed the sources on base
`d4696c82fe4ad3e8ac177252df7fdf12ac9858b4`. The integrator ran Lean
separately. No human review or priority assessment is claimed.

| Module | Reviewed SHA-256 |
|---|---|
| [PointKernel](../formal/FrontierResearch/Hierarchy/PointKernel.lean) | `cc60e43eeab640d05fe3655885b07e11e8b1164bd055e9837cb0020f218da3e6` |
| [PointForms](../formal/FrontierResearch/Hierarchy/PointForms.lean) | `676e273ea0465b7f900dcd622ce47e8c488997915492076fd992bae842022862` |
| [PointSlot](../formal/FrontierResearch/Hierarchy/PointSlot.lean) | `e52ed804e3d4aa8a6ec9159c12468ed8d85cd97aeef70fbd65cb74009baf86e4` |

The reader checked the following points.

* Restoration and uniqueness allow arbitrary data. The indicator of
  a generated equivalence class is used only in the invariant. The
  implementation closes the literal sample trees with a gate. The
  claim distinguishes arbitrary arguments from realizable edges.
* The two enumerations use respectively all syntax and normal syntax
  with η-redexes permitted. The second assigns the same reader to
  every free name. Parsing covers partial and later applications and
  works under binders. In the induction for the second reader the new
  right witness may grow. The left form strictly decreases. The node
  test uses depth zero even under additional binders.
* The two fixed readers precede the choice of arity and marker list.
  The exact deed precedes the input pairs. At arity n+2 the marker
  indexed n+1 is first by the order of `feed`. The table realization,
  normalized bit and raw code comparison use that same marker list.
  The restricted family is nonempty since it contains λz.X for closed X.

The initial route used a b and a I as motivation. In the checked proof
the binary example is a (b b) and a (b I), avoiding the η-redex in
λa b.a b. We also clarified the one-way substitution argument and
where support is measured. No blocking issue remained.

The first combined modular replay passed. The standalone build then
exposed collisions in the concatenated namespace. We qualified
`Commands.call`, `Budget.unrestricted` and `Budget.gate`. The reader
verified these were the only changes to the previously read module.
Both the modular check (1,450 declarations, 141 modules) and the
standalone check passed with fresh kernel replay on Lean 4.33.1 after
that change. All 1,402 pre-existing axiom sets were preserved.
