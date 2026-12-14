# Review of the finite expansion and the guarded argument

14 December 2026 · [Issue 84](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/84) · base `63a78064d3a6f514cbbc78854545178f33322f01`

[Question and approach](../notes/2026-12-14-point-saturation.md)

## Readback and attempted failures

Independent AI review of the eight Lean sources
and of the ordinary construction, followed by local
proof and dependency checks. No human review claimed.

* C151. The weakening and substitution lemmas preserve
  the distinguished head on the left of an insertion.
  The simulated parallel step at an inserted lambda
  keeps both reducts of the old application children.
  Below an unconsumed insertion the last field is
  still the new local. Inserting all d binders at h
  yields ηᵈh. The result uses a full representative
  on only one original side. In contrast h and ηh
  coincide after widening by one but the original
  terms do not agree.
* C152. The hereditary region permits whole h I^j
  for arbitrary j. Only the shorter ones matter.
  Two samples B K and B K′ give agreement at a
  normal representative by C105. HighUse still
  permits **unexpanded** arguments even though the
  actual use in allUses expands h throughout.
  A special filling is obstructed only when its
  final argument has no redex and fails the full
  test. A high dummy slot h h works for d>0.
  An empty list of extra arguments, a missing
  binder and arbitrary excess applications are
  all covered. At depth zero use the direct
  comparison clause.
* C153. The long Church tuple consumes N fields
  and a selector. Corrected the order to N+1.
  Neither x and ηx nor expressions that become
  identical on expansion can be independently
  assigned by the tuple test. This is why C151
  must be used for reflection. Verified the
  probe-only induction for Pⱼ Pₗ^m and Kᵢ Pₗ.
  At λz.z x the root test alone misses x, while
  the binder receives a positive probe in the
  traversal. At x x the second x survives in
  a data field. Initial partial probes contain
  no selected calls. Treat maximal designated
  prefixes as neutral packets in the surrounding
  calculation, using the absence of external
  names in R apart from x. A packet has exactly
  one q-name at its head with three fields, hence
  cannot properly contain another packet. The
  first field makes the classes injective.
  Use R* **after** normalization in the certificate.
  Checking certificates at Simple X and deriving
  the application instance are ordinary steps.

## Commands and outcome

Lean 4.33.1, one thread. In formal ran `lake build`
and `lake env lean AxiomAudit.lean`. All 2,886 old
entries kept their dependencies. The 59 new entries
use only the permitted foundations. From the root
`python3 scripts/check_formal.py` passed including
fresh replay on 2,945 declarations in 291 modules.
`python3 scripts/standalone.py --check` initially
found that atName could also refer to Interpolate.atName
in the flattened file. Qualified ContextTest.atName
twice in PointSpineRegion. Rebuilt with unchanged
audit output, then the standalone check and fresh
replay passed. The original ambiguity was specific
to concatenation. No proof assumptions changed.

| Source | SHA-256 |
|---|---|
| [PointShortHead](../formal/FrontierResearch/Hierarchy/PointShortHead.lean) | `2650fb5fa974a2a08b3de434ee267724d19ccdca5918015f16070fe79ebe8fda` |
| [PointHeadSpread](../formal/FrontierResearch/Hierarchy/PointHeadSpread.lean) | `c14c58e643eec226a39c81a117ed77573350de7dd756729173409ae848c24550` |
| [PointSpinePack](../formal/FrontierResearch/Hierarchy/PointSpinePack.lean) | `c7b597ff522381031602b96cda73b7291795d7f96bf21639018db1bd50c23d89` |
| [PointUndoPad](../formal/FrontierResearch/Hierarchy/PointUndoPad.lean) | `d1e9c5ebbe73d750ea5f6f8a87d23121dbc8631916dace825e07bbde98c9ba93` |
| [PointSpineRegion](../formal/FrontierResearch/Hierarchy/PointSpineRegion.lean) | `b5b0b13a718e7f0ca3b3e693e08ea6aea9c3eebee19943d72fb835e1e6cb2efe` |
| [PointAtDepth](../formal/FrontierResearch/Hierarchy/PointAtDepth.lean) | `3b140e6cf626217e8a12a2cf474cd2039da4d7d4d38b9ad167b4f1123e38682c` |
| [PointObstructed](../formal/FrontierResearch/Hierarchy/PointObstructed.lean) | `3cac240479fc79909009334f528fb14bd87f195259160f295967864025925708` |
| [PointSpineErasure](../formal/FrontierResearch/Hierarchy/PointSpineErasure.lean) | `1653bc91994d66fc73d8d28a7243b1e3f13b0ec7e1cb46cb7762aa44818c0ab7` |
| [C151](../research/claims/C151.md) | `fd1807d709d4de7ce4851998e1cd4ca7285948d6e1232098053466e8f97c4691` |
| [C152](../research/claims/C152.md) | `1f0ce51c85c29de07f58c1bcb5a1c29a8a966c10b358341c5094c457a2484146` |
| [C153](../research/claims/C153.md) | `01db1e447015dbe840f3524c36c444b63d39d43dcb0d4790bbe8cf8a8f7fdcc9` |
