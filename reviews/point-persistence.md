# Review of generation and the two deed tests

14 December 2026 · [Issue 84](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/84) · base `b48848b1915295b2aec025a736961200d1ddaee0`

[Plan, earlier arguments and boundaries](../notes/2026-12-14-point-persistence.md)

Independent AI readings and an integration review covered
the statements, ordinary meaning and formal dependencies.
External mathematical review is pending.

## Formal results

| Source | SHA-256 |
|---|---|
| [PointFrozen](../formal/FrontierResearch/Hierarchy/PointFrozen.lean) | `47ec24f3110490416baf0dce5bf3fb051b1a16d9623093c237112c464575ab0d` |
| [PointStamp](../formal/FrontierResearch/Hierarchy/PointStamp.lean) | `fd880eebbfe7ee312f91b58f86c0a8d52eb3bd37306f1fac13afa9ffdc85a2ea` |
| [PointPersistence](../formal/FrontierResearch/Hierarchy/PointPersistence.lean) | `2eb8dff0e5b4a97aa9c5d13f855ac1c2352706fb6bcfb16bf26ba383827fe0ad` |
| [PointUbiquity](../formal/FrontierResearch/Hierarchy/PointUbiquity.lean) | `8e1b7d9a9a8f22e3ff2c9c6f70cce50b4f56f4f689e6493be71d014171fdd19d` |
| [PointFan](../formal/FrontierResearch/Hierarchy/PointFan.lean) | `c820c254f3ac323832043a49b7c775c8b86152bcdee2fe3343f508c15f0830b7` |
| [PointOpposed](../formal/FrontierResearch/Hierarchy/PointOpposed.lean) | `8286e2fc77fd7c462baf047f5fd5bfa5665028da072601899393265bd9115b8a` |
| [PointTwins](../formal/FrontierResearch/Hierarchy/PointTwins.lean) | `fe8b9d73fd5a12c700b76c696dce7bd46326308b03b9ca3926a389f70b4b0541` |
| [PointRecur](../formal/FrontierResearch/Hierarchy/PointRecur.lean) | `aa958f0805e1d16e3ba8630ddd2f699cbff799a02a134ac19a1922a3514cda9e` |
| [PointReturn](../formal/FrontierResearch/Hierarchy/PointReturn.lean) | `32180e8082657c6eb55ebd8752e279ce133b308b6f6f4c578dce9c64a1220b14` |
| [PointCircuit](../formal/FrontierResearch/Hierarchy/PointCircuit.lean) | `62406a12704cf7cb43ec9d39075f6d887d40844bd21c22de32d97b1cf5b680bc` |
| [PointLiteral](../formal/FrontierResearch/Hierarchy/PointLiteral.lean) | `472b0d251f23879c1808ae74162182c59ba14eed4877839f86fbf5b22242dec2` |
| [PointNeedTwo](../formal/FrontierResearch/Hierarchy/PointNeedTwo.lean) | `823594b2fb41f82a6b08d27fc5cc06c858bc32b660b01ab5ed6acba6decbb4c5` |

**C105.** Checked the slot index under binders, selection of
occurrences in Stamp, lifting of independently moving copies
and the argument from an absent literal to an oriented
replacement. Persistence requires all descendants of one
reduct to contain the literal. Incomparability is needed for
the second argument, and the proposed test pair satisfies it.
The bound on complete developments covers all subsequent
reductions, without requiring a fixed position.

**C106.** Read back the usual pure β notions of occurrence,
rigidity and universal generation. The five parallel rounds
can expose the actual syntax of a closed target with redexes.
Every reduct of the loop returns by the grid. The comparison
of two lifted readings allows nesting and restores an outer
mark to the cycle, where minimality prevents a nontrivial
inner mark. Every descendant is required to have some path
to the literal. This is weaker than permanent presence.
The hierarchy estimate is ordinary.

**C107.** The first argument is at de Bruijn slot n in arity
n+1. Inputs are neutral, β-normal, with internal η-redexes
allowed. The open table is a left inverse up to β. Packing
can introduce normal literals. For C106 the reflection
argument therefore uses the nonnormal cycle. The decoder
and reset wrapper give actual η-free deeds. Diagram.codes
compares the raw wrapper to the normalized solution bit.
Checked the direction of inclusion. The false comparison
has the required property on each side even under the
restricted premise on retaining deeds. For the one-test
lower bound, the closed probe is arbitrary. The test delay
depends on its last marker reading and remains syntactically
legal. The arbitrary one-bit readout conclusion follows by
the ordinary positive and negative controls.

## Replay

With Lean 4.33.1 and a single Lean thread, the modular
`lake build`, `lake env lean AxiomAudit.lean`,
`python3 ../scripts/check_formal.py` and
`python3 ../scripts/standalone.py --check` passed in
`formal`. The inventory preserves the exact axiom sets of
all 2,359 earlier entries and adds 128, giving 2,487 across
236 modules. The modular and standalone fresh kernel replays
passed. These checks do not cover the ordinary extensions
below or settle the open complexity classification.

## Ordinary results

Independent proof review confirmed the two-stack machine and
lifting argument of C108. In particular the machine receives
its initial selector's code along with the program, normal
components are explicit, and cofinality holds by induction
on parallel rounds. Marks from distinct readings can be
coincident after advancing an outermost mark. Naming finitely
many residuals separately and using confluence establishes
the individual occurrence property.

In C109 the positive comparisons still hold at any retaining
probe. The joint witness for the negative ones uses chosen
counterexamples as constants. The fixed left body gives
the same three original bits for every T. A total selector
would compute a fixed-point-free map on syntax. No assumption
that the map respects β is used.

In C110 the frozen fields permit only idle steps. The
argument with an old field replaced by z precludes erasing
it. Neither test argument can be convertible to a proper
closed subterm of either checkpoint. In particular the
inner machine has a λ-exposing left child at each checkpoint,
while the test arguments have rigid left children throughout.
The mixed join advances outermost marks of both kinds first.
The two universal quantifiers over syntax and the missing
term are inside the probe choice. This is an ordinary
strengthening of C107. It does not give a test for when
an omission holds.

The final wording uses Ω in the empty case of C109 to
keep optional rigidity. It specifies outermost marks and
distinguishes the arguments K,D in C110 from admissible
source markers. These are clarifications from proof review.

| Claim | SHA-256 |
|---|---|
| [C105](../research/claims/C105.md) | `548492521841f78c42ccc7a05eed1f5b297accbc4f1d0e5feae85261c3148f8e` |
| [C106](../research/claims/C106.md) | `391357518a8b96abfc16a775f0ca9f2e0b53810db7edf19211afa18388ed81a4` |
| [C107](../research/claims/C107.md) | `13c77207def7d6f7016911ccc67816e96114fda41a158610c9031b50fb4055f4` |
| [C108](../research/claims/C108.md) | `1f0c8d23bad2d5ae504d94167ccb0bfcce12d2425f1481fb5840afe5e852de2e` |
| [C109](../research/claims/C109.md) | `c1f98a60f72f368e1b32193754390519c65a236e209bdba43e5747861d6febc4` |
| [C110](../research/claims/C110.md) | `80b0fd9faa514d2145e63e545c8c03ae532a0d65856becb309e0f086c831735a` |
