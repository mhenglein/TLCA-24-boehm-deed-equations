# Review of rigid readings and normal comparisons

14 December 2026 · [Issue 84](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/84) · base `f85f88a98b9c1d1375aa9f0b4fbebe526b8e4281`

[Route](../notes/2026-12-14-point-stock.md)

## Lean and ordinary statements

The independent AI reading found no substantive defect
in the six C133 modules. Check the `View` flag at each
binder. Its two interpretations need not be β-related.
Safety concerns presentations with a **displayed** use
of the tag, permitting arbitrary literal syntax inside
stock terms. The descent follows a smaller first
display even when replacing a stock member on the
other side by a much larger witness. The choice
function in `exceptions` has the stock as its domain.
The bound includes the empty family.

In `single`, the deed and retaining first reading
are fixed before the two promised inputs. Check
`rowFits`, `twoReadings` and `exactAt` against
`Rows.encoded`, `Diagram.codes` and `Probe.originalRow`.
This includes arity one. The disjoint pack variant
and generalization to finitely many stock pieces
are ordinary. Clarified after review that the same
finite stock must suffice throughout.

Lean 4.33.1, one thread in `formal`. The combined
`lake build`, `lake env lean AxiomAudit.lean`,
`python3 ../scripts/check_formal.py` and
`python3 ../scripts/standalone.py --check` passed,
including both fresh kernel replays. The inventory
retains all 2,817 previous dependency sets and adds
32 entries for 2,849 over 278 modules. No new axioms.

| Source | SHA-256 |
|---|---|
| [PointPebble](../formal/FrontierResearch/Hierarchy/PointPebble.lean) | `0635d1239630cdafe6db038d95440a9df65845b235c161c05428d5dc7e64fffd` |
| [PointStock](../formal/FrontierResearch/Hierarchy/PointStock.lean) | `a2fa9c7100388bf8a4b0ddb2f2924ee50f64b9a38f293895953799857b8e7256` |
| [PointShelter](../formal/FrontierResearch/Hierarchy/PointShelter.lean) | `539fa7e6b5f1fcd0d0f00dcca61076405bfd9fe860b3814fd7998672dea04850` |
| [PointFresh](../formal/FrontierResearch/Hierarchy/PointFresh.lean) | `ed33020ef577c67000dbd4bb4855f953a96e102abcec504ce6f147b36f877683` |
| [PointRigidRow](../formal/FrontierResearch/Hierarchy/PointRigidRow.lean) | `07ea6fce864c59f58c61548440fd608fb9384ec63f364e5bbf30ac194413f4ea` |
| [PointCoverRow](../formal/FrontierResearch/Hierarchy/PointCoverRow.lean) | `a49961d6caf60312cbe7a37229713a8fa98f1cb563135a9ea418534a9c142a45` |

## Remaining claims

* C134. Search for a **marked presentation**, since
  failure on an equation need not be computably
  enumerable. For the converse, all diagonal inputs
  are closed rigid even at divergence. The erroneous
  positive bit is the actual equality of the first
  reading with its application to the last. Clarified
  which bit is output in the two-row case. With
  changed first reading check C108 at its persistent
  checkpoints and C133 at proper presentations.
* C135 and C136. An independent reading also checked
  the descent on children in the minimum-size proof,
  the gate with its final I and the use of **relative**
  external indices for subtree comparisons. Closure
  uses both congruence and cancellation. The single
  ground rule of C094 concerns a different hypothesis
  on orders. C126 allows more contexts. The directed
  family argument gives compactness with the number
  of stock letters fixed.
* In the [tests](../tests/test_point_stock.py) enumerate
  two letters, their two possible alias partitions
  and the partial injective product tables on those
  values with I also allowed on the right. Compare
  against the [procedure](../experiments/point_stock.py)
  on every unordered pair with repetition of 28
  positive comparisons. All 406 cases pass against
  46 tables, including least theory and simultaneous
  failures. Further tests cover cyclic presentations,
  shifted indices, conflicting supports, syntax and
  arity. Run `python3 -m unittest discover -s tests -p
  test_point_stock.py -v` from the project root.
  This checks finite tables, without testing arbitrary
  lambda reductions by bounded search.
* C137. The independent check used actual Scott codes
  and J exposure, the exact tuple kernel at a free
  index, and stationary tag reflection to I. In the
  actual inputs the last argument of each body is
  closed. The review suggested the stronger counting
  argument. In it the full limiting signed theory is
  realized using compactness at fixed finite k, with
  fresh names for any external parameters. The finite
  tests evaluated there coincide with the intended bits
  even though the limiting tuple need not have been
  chosen as an encoding.

No claim of priority or human review. C134–C137
are ordinary proofs. The independent source readings
are distinct from the local executions reported here.

| Source | SHA-256 |
|---|---|
| [C133](../research/claims/C133.md) | `92170a66fb204011e1f2243e801ab14f1c825b1a8a14d8127493d6725466f16e` |
| [C134](../research/claims/C134.md) | `a3b4499ae5afbc0b11218e183c3034deb44c4b8c4c7faccce753fbdafb1c0a47` |
| [C135](../research/claims/C135.md) | `7ba8bb315781206ab5fb537972aec078c256c2d5832f6ae4ef831de1f7956db5` |
| [C136](../research/claims/C136.md) | `127be0e9a996eb4d9e3f033a76c3a54725bd2ed6e8397cca5f0a850bcc81a84e` |
| [C137](../research/claims/C137.md) | `05d7da211ace80f9c8dd15fdd4ca2d5ecc0c53f9fecb34f3ecfbc3f5bf1d8a2e` |
| [point_stock.py](../experiments/point_stock.py) | `fc079825921721108535ab7582596ca7f8d8d423d621b6027cf0ddee2886475e` |
| [test_point_stock.py](../tests/test_point_stock.py) | `3ab4d38b9045de5d8e5af24caea3f385345b0eeb251a9b92c32fbb1f07e6bb2a` |
