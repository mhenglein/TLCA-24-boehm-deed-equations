# Independent reading of the history with trailing arguments

14 December 2026 · [Issue 84](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/84) · base `87693926e8dad8aae87bf1eabde5deb58ded1b41`

Independent AI source review and the integrator's checks found
no material gap in [C092](../research/claims/C092.md) and
[C093](../research/claims/C093.md). Human review remains pending.

| Module | Reviewed SHA-256 |
|---|---|
| [PointStack](../formal/FrontierResearch/Hierarchy/PointStack.lean) | `1b38e97a7c3608e6501f5dc7851c00f694dc2ecd340e2ac5b7ddf7140135e485` |
| [PointCut](../formal/FrontierResearch/Hierarchy/PointCut.lean) | `dce1a04c988c830ad205cfbfb062a765143166197257e4adf23bde6e0416f50c` |
| [PointWindow](../formal/FrontierResearch/Hierarchy/PointWindow.lean) | `09092f6c317c41b7a8601ecbc8bf8a6cac1c55e8874e43a3476f7a584a057c3d` |
| [PointTrack](../formal/FrontierResearch/Hierarchy/PointTrack.lean) | `f3a24c1bb5c3d82c9e9a12d908bdbbb7e6c300a33782eea085e8d79a979827b6` |
| [PointFrame](../formal/FrontierResearch/Hierarchy/PointFrame.lean) | `756231c9093a687e1f17044434e3ec0071e709530744b6e76bc5e5ade41499a3` |
| [PointMoves](../formal/FrontierResearch/Hierarchy/PointMoves.lean) | `4bc82349d9f419fc25a8d0fe248ddf01cb7f2950cc356de38b280f4b3ec9bfba` |
| [PointPath](../formal/FrontierResearch/Hierarchy/PointPath.lean) | `1be42f0fa2531eccfeaf48ac6ad57243e06696cf90ef1e328e2d04ed9334cbf7` |
| [PointProjection](../formal/FrontierResearch/Hierarchy/PointProjection.lean) | `9f97257d9d180ce2366a9549bcc052757f009bd915aaf917d709a4bec6d9bdd6` |
| [PointCurried](../formal/FrontierResearch/Hierarchy/PointCurried.lean) | `6ac6de6566251a4d62fb0012a1e7fb80f6c30f4a9b4a86ee640f481a289a5e67` |
| [PointSpine](../formal/FrontierResearch/Hierarchy/PointSpine.lean) | `372cbdf8c5ba93f89f0a914294fbb062ed2d2e2f76f8a083856a19cddfcd3e06` |
| [PointLoad](../formal/FrontierResearch/Hierarchy/PointLoad.lean) | `501943d1e46b370a9904614ed92597bb3972f990941a4939735757accd5cad0e` |
| [PointNode](../formal/FrontierResearch/Hierarchy/PointNode.lean) | `0accfe74faebbb645b08414f45b3b38677e9ef3adf6c2147981f14af36f474de` |
| [PointPositive](../formal/FrontierResearch/Hierarchy/PointPositive.lean) | `e549fd35896359995bbd6b1c6603643bd20170c4c81aa4dbf8997b44e7c8fc16` |

* The explicit program has one delayed gate shared between
  its two commands. Selectors 1 and 2 and an identity sender
  implement the transitions. Right tuple at the front and left
  tuple at the rear give the claimed overlap. The operation
  quoteBody substitutes the future curried head literally
  throughout both tuples and the block.
* A centre change costs a block. Induction follows the tape
  derivation even when that block is empty. The common completion
  test handles different readings of the same application.
  When no payment remains it gives β-equality. Rear restoration
  may lengthen a tape. Cut.longer allows this at the front.
  Pending operators cannot be literal abstractions. The ordinary
  contraction case uses local substitution and zero-cost lifts.
* The proof shifts open terms before crossing binders. The
  condition Above on local substitutions imposes no closure
  requirement on the initial environment. The identity for the
  curried head uses the exposed lambda prefix by plug and refill.
  It would fail without the order hypothesis.
* Law.common quantifies over arbitrary environments, with
  normal comparison bodies. The converse uses the same closed
  assignment, which exposes k lambdas, including when k=0.
  Law.remainder restricts only closed assignments on the prefix.
  At k=0 its second test is vacuous. Law.deed realizes the row
  inside its proof and exports the exact bit equivalence.
  The normalized and raw bits agree. In Law.transfer the exposure
  test concerns the residual at the actual head index. A tail
  variable stays free. Exact input lengths follow from Input.
* The single-join semidecision at k=0 is ordinary. No claim in
  this review concerns the proposed syntactic quotient or solves
  the lower-order remainder.

Lean 4.33.1 passed modular and standalone fresh kernel replay
for 2,126 declarations in 195 modules. All 2,015 prior entries
retain their axiom dependencies.
