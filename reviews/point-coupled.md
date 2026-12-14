# Reading the coupled comparison and the guard

14 December 2026 · [Issue 84](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/84) · base `1944ae2b9d79e2ce7aeb0de54153ab7e0a2dabb3`

An independent AI reader checked the five Lean modules, notes and
ordinary claims in three passes. The integrator separately ran the
checks. Human review remains open.

| Module | Reviewed SHA-256 |
|---|---|
| [PointMerge](../formal/FrontierResearch/Hierarchy/PointMerge.lean) | `612a86a7e244b20b1dd9c873dfdba5d28fb0e8ecac98a7cf1edb80807a3edf6f` |
| [PointCoupled](../formal/FrontierResearch/Hierarchy/PointCoupled.lean) | `045efd0f80581f633bdd9b3ddaad20da7673a227c67adfab23b6ca947f9f46b0` |
| [PointLaws](../formal/FrontierResearch/Hierarchy/PointLaws.lean) | `9ff8d698b373bf3af9f01c9e569540d8ece38ae4640d9cf036d5d8893b277ad8` |
| [PointColour](../formal/FrontierResearch/Hierarchy/PointColour.lean) | `a4809fa3a164b399c8f46c70237df5d01054a25cd48d3b66ea95d592e2c5d880` |
| [PointPin](../formal/FrontierResearch/Hierarchy/PointPin.lean) | `d1a63dcc4b307222b29a7251be17527eaaf10f0fc2ced54bda6d8507d8d7dc3b` |

## Merger and first obstructions

[C074](../research/claims/C074.md) uses both command overlaps and
integer weights to exclude extra identifications, including with
divergent inputs. The reader checked the sign of the compensation in
the J cell, restoration of arbitrary reductions, retention of the
ordered pair of references, disjointness of the labels and the case
of coincident arguments. The indicator of a class is proof data.

[C075](../research/claims/C075.md) uses the raw k,p and a separate
hidden reference. Even with p=I and I =β ηI the reference can be
recovered. The diagonal chooses a delayed literal after the probe.
The separate fixed-first-reading failure in this module is binary.
The revised text explains why an arbitrary single-bit readout would
already be exact, using a reflexive equation and a negative bit.

## Full-set proof

[C076](../research/claims/C076.md) makes two closed-reading cases
exhaustive. The reader checked the marker position and the two
interpreted variables under binders. A partial marker application
has no reading, so a full marker cannot be parsed as an ordinary
application. Both tests on a datum mark are up to β. In a function
mark only the first argument is interpreted. Interpretation only
needs preservation on reductions. Parallel substitution and common
reducts handle all conversions. Applying the equality at two fresh
variables gives arbitrary open instances.

An initial necessary condition about extra identities led to the
stronger [C077](../research/claims/C077.md). The final proof needs
dependence on the result at I only on actual closed abstractions.
Both delays have this property syntactically. The fresh test uses
C006 and retention of the reference. In the closed test the
lambda-valued and rigid last readings are handled separately.
The fixed equations work simultaneously for all probes of the
actual normalized codes. Raw transfer is by Diagram.codes. The
unrestricted arity equivalence applies to the final failure.

The modular audit of 1,575 declarations across 148 modules and
standalone verification both passed on Lean 4.33.1 with fresh kernel
replay, preserving all 1,484 pre-existing dependency sets. These
checks do not settle the complexity gap or other implementations
of the comparison law.
