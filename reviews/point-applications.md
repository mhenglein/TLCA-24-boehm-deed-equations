# Independent reading of the application theorem and its limit

14 December 2026 · [Issue 84](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/84) · base `d5e44ab838f80b860d0565559153f8c2aa71b77a`

An independent AI reading of the ordinary argument and of the
four changed Lean sources found no gap in [C086](../research/claims/C086.md).
The same review proposed a sharpness example. A separate check
by the integrator and a second reading by the proposer agreed
on the argument in [C087](../research/claims/C087.md).
Human review remains pending.

| Module | Reviewed SHA-256 |
|---|---|
| [PointFork](../formal/FrontierResearch/Hierarchy/PointFork.lean) | `a1cc716e397981e225e392f6f2e3482c0c74ae95b62974462ee98639fd8208f6` |
| [PointTree](../formal/FrontierResearch/Hierarchy/PointTree.lean) | `497bcf05965377d614d5265f081d6ed08b2d31894e140d427ba0d2823fbb4fa2` |
| [PointPair](../formal/FrontierResearch/Hierarchy/PointPair.lean) | `46fad536818b6238d2db18609023fe253731591620d666d5a48076d3fe53aa70` |
| [PointForest](../formal/FrontierResearch/Hierarchy/PointForest.lean) | `cae13a4979a9607c592b873d0233d244f0ac53abe2b0d5289bcf2ca8a79bc2ba` |

The labelled clause of Read excludes an ordinary reading of s J.
A discarded argument must still be readable. Substitution beneath
binders and parallel contraction preserve these restrictions.
The earlier uses by [C085](../research/claims/C085.md) still
take the same readings. Its theorem statements are unchanged.

The candidate occupies index zero of a context, the other slots
are data and the trees use a separate supply of variables.
The only selected calls are generated at pairs of leaves, even
for repeated labels. The table receives j before i. The old
and pair labels are disjoint, expansion undoes each sweep and
the maximum height falls to zero. The argument uses η only at
terms β-convertible to abstractions. The extension to maximal
trees in the [note](../notes/2026-12-14-point-applications.md)
is an ordinary argument.

For C087 check cancellation at J and the tuple binder. A parsed
ordinary application has a rigid operator that cannot equal J.
Comparing p q with r recursively is legal only when p is rigid.
The three units of rank for a node pay for this application
and for both fixed normal constants. In particular this proof
covers arbitrary inner abstractions and prefixes. The merger
is checked. The parser and induction for this particular reader
are ordinary mathematics.

Lean 4.33.1 passed modular and standalone fresh kernel replay
for 1,902 audited declarations across 171 modules. The 1,865
previous entries retain their exact axiom dependencies.
