# Review of rigid outputs and recursive switch laws

14 December 2026 · [Issue 84](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/84) · base `54dc257e10a93381767ebbc171880a855ef5715d`

[Investigation and test ranges](../notes/2026-12-14-point-periods.md)

The independent AI source and proof readings found no
material defect. Human review is pending.

## Formal scope

In C123 the initial datum and function may be arbitrary
open terms. The two readings of a restored term have the
same number of J wrappers, so the iterate is simultaneous.
The result is eventual periodicity for a general function.
Swapping is invertible on the specified tuples. The text
now specifies the extra unused argument of the Lean pair
before its selector. The prime product in C123 is an
ordinary consequence of the checked kernel.

C124 uses the law on arbitrary terms, equivalent to the
open equation by substitution at a fresh variable.
A shorter rigid prefix would stay rigid after inserting
the rigid inner call. In the reflecting comparison a
return forces a genuine node, since a display never
denotes the missing head J. The first argument may itself
be a node. The comparison at that node is smaller on
the first side, which suffices. The last literals use
sizes 1 and 2, below each node. The conclusion covers
every pair of normal terms. The actual input predicate
requires neutral roots before wrapping the prefix.
Packing requires two prefix variables, whereas the
deed exists even at one.

With Lean 4.33.1 on one thread in `formal`, `lake build`,
`lake env lean AxiomAudit.lean`,
`python3 ../scripts/check_formal.py` and
`python3 ../scripts/standalone.py --check` passed.
Fresh modular and standalone kernel replays passed.
The 2,537 prior dependency sets agree, and the 82 new
entries give 2,619 declarations across 250 modules.
No new axioms were added.

| Source | SHA-256 |
|---|---|
| [PointRotor](../formal/FrontierResearch/Hierarchy/PointRotor.lean) | `b44bfa5f759f1274621020fa4ffb2509149f9238b302f07fd54aed1ad26a1c03` |
| [PointOrbit](../formal/FrontierResearch/Hierarchy/PointOrbit.lean) | `d8b304d456f7ad5877d68718e885b0b62489917e6c29463abeae57d72ce7a61c` |
| [PointPeriodic](../formal/FrontierResearch/Hierarchy/PointPeriodic.lean) | `cf80dcb10e9b0a4f5d40b196d3e42f6a824b511c0b748b90ebc94aad4c54fdb7` |
| [PointSignal](../formal/FrontierResearch/Hierarchy/PointSignal.lean) | `c7e80fca020fbe9da1bacb856fadb70e0e9a13f56f54308cfa7838f3300c4747` |
| [PointPlayback](../formal/FrontierResearch/Hierarchy/PointPlayback.lean) | `8cecddef244b7f69553dd49dd4a057ab3f496deec71201a9208b5f3a7406b75c` |
| [PointReverse](../formal/FrontierResearch/Hierarchy/PointReverse.lean) | `5ff60fee78ed911d009022cdd7d511aef98f72db9eecbda0eb7e11c4248a510e` |
| [PointListening](../formal/FrontierResearch/Hierarchy/PointListening.lean) | `93efcfedc2855b163e4c544ac8c473a0aca3ac54885908c35508667586287a08` |
| [PointSound](../formal/FrontierResearch/Hierarchy/PointSound.lean) | `78e5f5e12cf361048fd82c65e4f1580e87bcf9b52d16f9d1ef41692fe9a5f262` |

## Ordinary argument and computation

For C125 the independent checks included coincident
endpoints in the second merger and both directions
of the control test. An altered control can be an
additional first argument for an equality, but is a
small literal and cannot continue a cycle of states.
The descent uses finite expansions. A derivation
without a leaf cannot witness success. A repeated
child is a single expansion shared by all copies.

Neutral blocks are applied generically before any
actual instance. Slots are passive, and the normalized
generic terms preserve normality of the next context.
The proof for A first transfers descriptions directly,
so it does not assume its own simplicity. All closed
solutions are allowed in the variables-only case with
the stated order requirement. No converse implication
from original inclusion to encoded inclusion is used.

The seven finite checks passed with Python 3.13.13.
They test the two quotients and the individual cycles
directly as well as the structural decision procedure.
They do not establish the unbounded mathematical claims.

| Source | SHA-256 |
|---|---|
| [C123](../research/claims/C123.md) | `2aa80d72e537b179e7b34f0051f5b4ade5c974e43f045b6ec62123dbafd4a8dd` |
| [C124](../research/claims/C124.md) | `c64e881038b88886639f8236e467c48f71d06cb7e153b7a8c0613be356da9d01` |
| [C125](../research/claims/C125.md) | `abd8a552c0c0c490640d66bb3ae24fead064bf3207ebc536ac89d85094f586ec` |
| [Procedure](../experiments/point_periods.py) | `bda03906c40559fdea555644c764ce3d4877a628f011cbd6eabd3c9291f9f9cb` |
| [Checks](../tests/test_point_periods.py) | `72469f4a66a89a409e498af18b5a659cc3f6f62d392740a08020030c2ff775cd` |
