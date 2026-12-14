# Review of the independent numeral tests

14 December 2026 · [Issue 84](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/84) · base `2171788382c2f963589c9002b4feed0f1e0f8d95`

[Route and variants](../notes/2026-12-14-point-binary.md)

## Checks on C130

Two independent AI approaches supplied and challenged
the branch construction. One reviewed the final thirteen
sources and the two ordinary applications. No outstanding
mathematical objection in that review. Human review is
pending. No priority claim.

* The initial sketch needed care with dummy arguments.
  Check `material`, `entry`, `programMap`, `supplied`
  and `tester` in sequence. A raw argument is untouched
  by the narrow path that builds its application to an
  actual public numeral. A bare branch program is not
  implicitly applied to the identity. The existential
  controller is supplied without an axiom.
* Starting at dimension zero changes the initial choice
  at coordinate zero in the first sketch. With the actual
  `saved` definition all new pairs use a reversed entry.
  At level one, entry zero initially ends in b n₀ and
  the translation changes it to a n₀. Proof by induction
  uses commutation only on sufficiently large states.
* In `Shade` the label is the original entry function
  on all bit strings via clipping. It holds pointwise
  modulo β. Stored literal vectors have one entry per
  supported address. `Shade.restore` treats independent
  reductions of all these copies before duplicating
  them, and `Shade.unique` inverts the translation at
  one common branch. `stateKernel` only compares the
  supported entries at a fixed common dimension.
* Read back `Binary.independent`. S,T are closed and
  fixed before any programs. It asserts both rigidity
  statements, the exact ordered kernel and the iff for
  every numeral. There are no closedness, normalization
  or syntactic restrictions on the sampled programs.

Lean 4.33.1, one thread in `formal`. Individual source
checks caught and repaired a clipping rewrite, an
instance annotation and elaboration of the preservation
predicates. The combined `lake build`, `lake env lean
AxiomAudit.lean`, `python3 ../scripts/check_formal.py`
and `python3 ../scripts/standalone.py --check` passed.
Both fresh kernel replays passed. The audit retained all
2,711 previous dependency sets, adding 106 entries for
2,817 over 272 modules. No new axioms.

| Source | SHA-256 |
|---|---|
| [PointCube](../formal/FrontierResearch/Hierarchy/PointCube.lean) | `f02d8dffe576f41b17cdef640d13eed4cfd03b9336961572ed7e388d7bb6cea2` |
| [PointCorners](../formal/FrontierResearch/Hierarchy/PointCorners.lean) | `dd042479af4e594958cd1388cfdfb5b8c9ffeacbeda806bfe46e194a35e77760` |
| [PointPacking](../formal/FrontierResearch/Hierarchy/PointPacking.lean) | `75e606487221e837bfdd4101a40ab153dbf098454e2cbe38cf751520e36a6f24` |
| [PointMaterial](../formal/FrontierResearch/Hierarchy/PointMaterial.lean) | `3f66e91ed436a3d771f927a3c9fc4bc966aaad249f1cbac0245d15be5230b527` |
| [PointEmitCube](../formal/FrontierResearch/Hierarchy/PointEmitCube.lean) | `5a09b7ad8fb2ffeb2cfeac94b1650e8d14f8f2e4c367859f19b01217e42ea6ff` |
| [PointDispatchCube](../formal/FrontierResearch/Hierarchy/PointDispatchCube.lean) | `2e7adba084fab5b0e60c2310cf628740b17bd0dd019f0a01783b6316ac8ecdd1` |
| [PointLaunch](../formal/FrontierResearch/Hierarchy/PointLaunch.lean) | `9c5955c3548194fec2ff34c00ceb91f0c1afb3f82959a882533223063c5b22ad` |
| [PointMovement](../formal/FrontierResearch/Hierarchy/PointMovement.lean) | `56ad9bc9f4e811c2a9ee5b6aedcbd67e2ff4da8d0cf1392eae230921301a651d` |
| [PointAssemble](../formal/FrontierResearch/Hierarchy/PointAssemble.lean) | `192f754249f4e5dac046234f4b28c6c1013d3f2f92d19d766a4ae5a8fb446d0c` |
| [PointShade](../formal/FrontierResearch/Hierarchy/PointShade.lean) | `9a329dd44c931b52213b9bd8bee33e8f8b88e8500fedbf73a5ff42e17f7c1aef` |
| [PointReadCube](../formal/FrontierResearch/Hierarchy/PointReadCube.lean) | `b74bd298c2f0309072c2cc908a937e6de89452caed51c2e5436c065160bd2aa7` |
| [PointRebuild](../formal/FrontierResearch/Hierarchy/PointRebuild.lean) | `18b8964bcddec00686d5ec745b74805178fc0d62ad52471a5a12b300e1ea8c6a` |
| [PointCubeTest](../formal/FrontierResearch/Hierarchy/PointCubeTest.lean) | `831048920ba34213de9c6e27da7c073182b3ca089d7af90def60a0371a946d7f` |

## Ordinary uses

For C131 inspect the actual free-index identity. Both
programs respect the control equivalence before abstraction.
Recovering the data uses a single application afterwards.
A finite witness tree is selected by descent on the
first display, with no bound on the child state numbers.
Check J exposure separately in the implementation since
rigidity alone would allow extra matches in the display
proof. No term in the new controller has to be a normal
input body in this use.

For C132 require genuine reducts in the program fields,
in addition to tracking data classes. These preserve the
variable head of the program in the proof aligning leaf
positions. No shorter prefix on its path can be a complete
six-field frame. Other public parameters may be used in
both observers. Interpret the same annotated reduction
simultaneously on all targets so that the finite set of
indices is available before choosing one. Changing the
starting orientation on the target leaves the relative
differences unchanged. The fixed-level kernel checks
the range counterexample.

| Source | SHA-256 |
|---|---|
| [C130](../research/claims/C130.md) | `9492dfe4e0174cd1b04bafdd53cf824fb1483e6133c4f9f0742d321b3b197b74` |
| [C131](../research/claims/C131.md) | `e930c15b63ad10837f1bbe4f719a639dcc983baea4b8542caba9d7ef4fd5bf66` |
| [C132](../research/claims/C132.md) | `7b970f94d9d986daa2f8ac3c56713b201412c625ed2bff148a61e8891149f5de` |
