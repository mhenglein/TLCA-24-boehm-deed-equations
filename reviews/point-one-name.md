# Review of a fixed equation in every positive arity

14 December 2026 · [Issue 84](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/84) · base `138574a38074f1cf2231382c2805ea5d6183b039`

[Route and cross-check](../notes/2026-12-14-point-one-name.md)

## Readback

Independent AI construction and readback. No external
human review is claimed.

* C164. `Rigid` quantifies over arbitrary β-convertible
  abstractions. Rigidity of b r excludes a second leading
  binder in b, even if r diverges. The case proof inspects
  no ordinary program normal forms. The decisive step at
  a free head with one operand discards exactly one
  argument. The special assignment λx.x N realizes it
  with the outside d still rigid. Constants that can
  produce a lambda at d never obstruct either forward
  implication. The clean guard is not asserted true
  in this case.
* The conditional merger is applied to exactly d,ηd
  in the cancellation case. Its reflexive escape is
  impossible there. The reverse implications are for
  the expanded premise and the pair with a common left
  side. The latter pair varies with the instance.
* The two streams in C119 take syntax templates with
  all external names replaced by the pair [Z,N].
  Cumulatively testing through i ensures a failure at
  j leaves fewer than j+1 classes. In the other direction
  the list covers all closed N. The fresh-variable
  objection holds even at total indices. The reduction
  maps are represented in the project sense, with the
  usual machine interpretation supplied by C067.
* The syntax proof checks `Full (n+1)`, including n=0,
  and both η counts for all eight sides. The same shared
  markers serve all equations. `Compare` measures the
  actual solution sets for each probe domain and code.
  No inference of equality of inputs from equality of
  solution sets was used.
* The ordinary sharpness argument uses both alternatives
  in C095 and gives a nonuniform finite lookup. Fixing
  one more side bounds the other in the first alternative
  as well. This does not restrict forward inclusion.
* C165 is ordinary mathematics. A second reader obtained
  the same finite reset from C051 and checked the exact
  boundary on totality. A neutral replacement preserves
  syntactic promises and does not put an unreduced β-redex
  at the head. The free argument for original comparison
  needs arity at least two. An unsolvable head can never
  satisfy the informative branch. The local test does
  not give an individual lower bound above Π⁰₂.

## Sources

| File | SHA-256 |
|---|---|
| [PointArms](../formal/FrontierResearch/Hierarchy/PointArms.lean) | `2d7270191573d3584ccdd713f28618efbe386c949f639beefd893f65a0195daa` |
| [PointHandler](../formal/FrontierResearch/Hierarchy/PointHandler.lean) | `64b65d92368353836921820b1684d47e397f9f9f23f7384db25fc39f4e727f23` |
| [PointFixedRows](../formal/FrontierResearch/Hierarchy/PointFixedRows.lean) | `e27a045ade1c260b03b2511d40ee9d6deb167a8e4487463b7ed2ab5f9403bcdc` |
| [PointOneName](../formal/FrontierResearch/Hierarchy/PointOneName.lean) | `f035ef95a9bd9fc6d24e8cd49b5fd85ffff7675960a9d3c1d388ac44a2812284` |
| [PointOneShape](../formal/FrontierResearch/Hierarchy/PointOneShape.lean) | `db5b90dc1574a5d0ab1f15c42ad37a57c0e9f547b896aa5cc93fed10052accff` |
| [PointOneTest](../formal/FrontierResearch/Hierarchy/PointOneTest.lean) | `447dbe029e4e43d73e8b603abbddbea7a6180842101b4a219a21ed3318c906fd` |
| [PointOnePrograms](../formal/FrontierResearch/Hierarchy/PointOnePrograms.lean) | `37086d2f7491467974ed450863d9ff0b2b6393301d55e89d0e265cf1b5239143` |
| [PointOneReduction](../formal/FrontierResearch/Hierarchy/PointOneReduction.lean) | `e7874eb0caa1c445cb59fc67710712eaa1b50b39f6a44c6f67bde89efccbfab2` |
| [C164](../research/claims/C164.md) | `a8c1ebbecb4798ca1383f87ec8f098f82f0f91d1f53b7bd696bd392c95055df5` |
| [C165](../research/claims/C165.md) | `8299fdba60db4e0d02f8dfc71f059962e4c70a2fb1b7072d6d26fa079b0a7d41` |

## Checks

Pinned Lean v4.33.1, single thread. Ran `lake build`,
`lake env lean AxiomAudit.lean` and
`python3 ../scripts/check_formal.py` in formal.
PASS including fresh kernel replay. The audit kept the
dependency sets of all 2,945 previous declarations
and added 57. Total 3,002 across 299 modules. The only
permitted dependencies remain propext, Classical.choice
and Quot.sound.

`python3 ../scripts/standalone.py --check` PASS with
warnings as errors and a separate fresh kernel replay.
Python 3.13.13, `python3 scripts/research.py build`
and `python3 scripts/check.py --experiments --receipt work/one-research.json`
PASS including registry, links, 105 tests, E001 and
E002 with expected UNKNOWN. The Python checks cover the
project infrastructure and prior examples. The universal
claims here rely on the proofs above.
