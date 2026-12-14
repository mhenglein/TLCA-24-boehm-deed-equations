# Review of rigid substitutions and shared arguments

14 December 2026 · [Issue 84](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/84) · base `0f7055bb8c03fef35fc31eb11ae367f1a19fbe35`

[Route, corrections and test ranges](../notes/2026-12-14-point-sharing.md)

The independent AI readback and mathematical challenge
found no unresolved defect. External review is pending.

## Formal scope

C126 uses a rigid source family. Replacements need
no such assumption. The maximal marked comparisons
can be made under binders because a reduct of a lifted
slot cannot contain the new variable. An essential
slot can have several independently reduced copies.
The calculation of support accounts for all of them.
Distinct original names must have disjoint sets of
colours for the necessity proof. Necessity for all
independent substitutions uses an injective coding
of the pairs. The last statement was suggested in
review and checked after addition.

In C127 all free indices in the two contexts designate
slots. A fixed shared external parameter would be a
different problem. Review supplied the counterexample
now included there. Read back the exact mask, fresh
slot indices, the proof of a second abstraction and
the two directions of the disjunction. Diagonal gives
the converse and order, and is unnecessary for the
forward implication.

C128 cancels η only on rigid terms. The parallel step
under the extra binder retains its budget when lowering
the weakened substep. The test on the quotient allows
both orientations of the conditional crossing even
with coincident endpoints. It does not implement
unconditional erasure of the whole control.

In `formal` with Lean 4.33.1 and one thread, the first
modular replay passed. Standalone assembly initially
resolved `dichotomy` to an earlier declaration. After
qualifying `Seeds.dichotomy` the dependency report
was identical and standalone passed. With
`independentIff` added, `lake build`,
`lake env lean AxiomAudit.lean`,
`python3 ../scripts/check_formal.py` and
`python3 ../scripts/standalone.py --check` passed,
including both fresh kernel replays. All 2,619
prior dependency sets remain unchanged. The 92
additional entries give 2,711 declarations across
259 modules. No new axioms. A final comment in
PointColors says “different index” to cover distinct
indices with identical terms. The replays immediately
above preceded only that comment correction in the
Lean files.

| Source | SHA-256 |
|---|---|
| [PointSleeve](../formal/FrontierResearch/Hierarchy/PointSleeve.lean) | `6be87933e677b69689671c191a2a95640db3b3e34db9dcd658d5c8e620814d14` |
| [PointRotationEta](../formal/FrontierResearch/Hierarchy/PointRotationEta.lean) | `3e6ab0e190e18036bee994e8762e45d4f1629cd7f8f0bca44893e5c9cb3a2949` |
| [PointLook](../formal/FrontierResearch/Hierarchy/PointLook.lean) | `b2a531364e9fb3c50caf24c0c94cc8bfbfa2f847b140e3c414fc419a5f236039` |
| [PointSeeds](../formal/FrontierResearch/Hierarchy/PointSeeds.lean) | `7ee6c4f66123cb57775cff765e25820fc8b6ee3cae46d7f33d9289a4a3814852` |
| [PointPresent](../formal/FrontierResearch/Hierarchy/PointPresent.lean) | `b414b762395ed4421dc881f2b4a148685c1282c7aa0a190a8c8f57c80513f631` |
| [PointSupport](../formal/FrontierResearch/Hierarchy/PointSupport.lean) | `c3d2122d20b0cb5cb7da53790df36bb7ad793a599f969525f2cc97b1032ece10` |
| [PointColors](../formal/FrontierResearch/Hierarchy/PointColors.lean) | `fdafbd1ab5da237b5ef1f8b826e1804d9ca7e1956e256aba971122d8f2be1301` |
| [PointCopies](../formal/FrontierResearch/Hierarchy/PointCopies.lean) | `b89872eb4e6b78274279634f585b2d63b7b868b05ac5aba1bd7c752ca7c94452` |
| [PointSharing](../formal/FrontierResearch/Hierarchy/PointSharing.lean) | `710f1c00f34232d9ab414a88600042a96d5aa66444a10fd269e48e004f08599a` |

## Two-probe proof

For C129 the induction allowing opaque labels under
binders uses only labels on the current external
parameters. Earlier enclosing locals are external to
the smaller subproof. No new binder captures any
label. The size used there is the display size with
each extra atom counting once. A vacuous first field
erases **all** control-dependent fields at once.
Removing these controls from inner calls first ensures
the correct test for vacuity at enclosing calls.

The V⁺ case needs both recognition of the last
variable and absence of this name in the preceding
node. Otherwise a lambda ending in a call on its own
binder could be mistaken for an expansion. Check a
change of last field by comparing the original smaller
node with its altered copy. The two class implications
use (1),(3) in both cases. Reflexivity and a comparison
false at every original candidate force the one-bit
readout and rigidity of the last probe value. This
checks the lower bound against arbitrary closed probes.

The pair at the end is neutral before closing with
exactly the stated prefix, and nonrigid last readings
give identical answers. Rigid readings force the
premises when either one succeeds. The erasing reader
separates the two equations. These are ordinary proofs
using the checked dependencies.

Six Python tests passed under Python 3.13.13 after
correcting the independent comparison test's treatment
of L. They include exact-arity bodies and a separate
comparison by recursion on the fields. They are finite
checks of the algorithm, with no assertion about the
unrestricted decision problem.

| Source | SHA-256 |
|---|---|
| [C126](../research/claims/C126.md) | `0e905c7c475ababcf97196765ffa06783e607add0bfc3e92bae40deb53560f86` |
| [C127](../research/claims/C127.md) | `df0868b2cf3fd33183983f2d68ddbe7af46c1c1309cea147e7e60efface5b10c` |
| [C128](../research/claims/C128.md) | `d00d5506cb41677e9df4637498c8447c1f2b84514d58d9ca20ef7e18a4b2bb27` |
| [C129](../research/claims/C129.md) | `2595c38d345c0dd617cd8293505eb5e351684b32ff4fbba30522d7a0e38bd678` |
| [Procedure](../experiments/point_sharing.py) | `7ce531f9ff832d5eae8c419965de82e0207e6b3e20862ed656796bf4bc791bbd` |
| [Tests](../tests/test_point_sharing.py) | `ca90b9b779ec894efa51c981dc34412153368e446717d210f3673097e89c8838` |
