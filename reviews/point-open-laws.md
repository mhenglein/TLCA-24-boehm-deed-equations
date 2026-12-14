# Independent reading of the typed reader and its applications

14 December 2026 · [Issue 84](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/84) · base `ca9900f464a100de3d94849b8a268261b591b561`

Independent AI source review and the integrator's readback
found no material gap in [C088](../research/claims/C088.md)
through [C091](../research/claims/C091.md). Human review
remains pending.

| Module | Reviewed SHA-256 |
|---|---|
| [PointMachine](../formal/FrontierResearch/Hierarchy/PointMachine.lean) | `789b13b4e9240718dede035319b36daad50fa4445c87568a4cd9933bf0d0318b` |
| [PointTyped](../formal/FrontierResearch/Hierarchy/PointTyped.lean) | `06af0f78d065a969ec3e8293dbabbb4bb8047a6a6a9496c444dd7626b11610a1` |
| [PointDistinct](../formal/FrontierResearch/Hierarchy/PointDistinct.lean) | `3f1ce0634a7fe0e45a919f7577734126979508cf304ac29572b9e9045260c10b` |
| [PointSubstitution](../formal/FrontierResearch/Hierarchy/PointSubstitution.lean) | `f5cecafd10e77a74608c2f90acd8d0005ca2025fdf4c9f2479c07798151095ca` |
| [PointRestore](../formal/FrontierResearch/Hierarchy/PointRestore.lean) | `567163af9d6ac534fb15bef55e98e005ec7c0c4a43a07430f07dc18343a7f17f` |
| [PointTransfer](../formal/FrontierResearch/Hierarchy/PointTransfer.lean) | `7fc4ccd8478aa42a9de7f648334ff6b6051b4dd08405899347809e091432d6a0` |
| [PointPorts](../formal/FrontierResearch/Hierarchy/PointPorts.lean) | `7ee79e5ea8f1d4e2e6b81276923a2039dfa62895bc0fc706a19d88f8ea962a66` |
| [PointEdges](../formal/FrontierResearch/Hierarchy/PointEdges.lean) | `04b593fa9261493f0d75b57851c51f2f2dc0b3afe81c00143f77894f31372c02` |
| [PointShared](../formal/FrontierResearch/Hierarchy/PointShared.lean) | `f61423b31fa1dd7eb84a5be7e04d645205ff76406aff517b047b3172cce07cb9` |
| [PointLaw](../formal/FrontierResearch/Hierarchy/PointLaw.lean) | `2b2b9973328557229f053747c6c13b0ddacc01b71b588ae44e9b73eae08d628a` |
| [PointInitial](../formal/FrontierResearch/Hierarchy/PointInitial.lean) | `13f68b17e8546c3d6033b3251f29116dfaa8829332a5f98551155df111d448c3` |

The special programs use distinct gates. Neither a gate nor Δ
can be small, although bare occurrences may be general. Thus
partial prefixes beginning at self-application cannot be ordinary
applications in the grammar. Check the abstraction case of a
change in type and substitution through a binder. External tail
meanings must be shifted with depth. The restored path for an
ordinary β-contraction includes the substitutions into both
fields. The zero-cost case and projection supply reflection at
the same closed assignment for all normal inputs.

In [C089](../research/claims/C089.md) a hit is an equality at
a continuation. Testing it at I and at the reconstruction map
forces image membership even for malformed open terms. The fold
retains the projection and handles either direction of the hit,
repetitions and the empty list. The single projection assumption
is used for every endpoint. In [C090](../research/claims/C090.md)
the arity is n+2, first index n+1, last index zero. The reversed
list and unused middle names are legal. The proof splits on
conversion to a lambda, using two rows in the rigid case. It
uses β at the exact normalized equation. Diagram.codes justifies
the raw statement.

In C091 taking the reader itself as the candidate is justified
by unfolding, without assuming its exact deed. Use realization
in every model here. Substitute tags for preservation. The
consequence theorem uses all closed abstraction-valued solutions
with tails still free. The deduction of recursive enumerability
for the finite concrete syntax and the [strict limitation](../notes/2026-12-14-point-open-laws.md#outcome-and-a-strict-limit)
are ordinary proofs. The review led to clarifications of the
prefix, substitution and model hypotheses. No result here
identifies [Q008](../research/questions/Q008.md) with recovery.

The first modular check of the first ten modules passed. Its
standalone build failed on ambiguous names. Qualifying
`Budget.gate` and `Budget.unrestricted` fixed this without
changing the proofs. The reviewer also checked those changes.
Both replays passed after repair and again with PointInitial,
using Lean 4.33.1. The final audit covers 2,015 declarations
across 182 modules, preserving all 1,902 previous axiom sets.
