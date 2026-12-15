# Check the Lean proof

From the repository root with Python 3.11+ and Lean 4.33.1 on PATH, run

```sh
python3 scripts/check_formal.py
```

This builds [the aggregate](FrontierResearch.lean) without any package dependencies. [AxiomAudit.lean](AxiomAudit.lean) reads the compiled modules and lists each theorem with a Lean source range, including proof-valued structure projections. The [checker](../scripts/check_formal.py) compares all module names, theorem names and exact axiom sets with the checkout and [inventory](audit.json). It rejects project axioms and unexpected or absent declarations. The allowed foundations are propext, Quot.sound and Classical.choice. The checker then runs `lake env leanchecker --fresh FrontierResearch`. This replays the constants in a fresh environment using the same Lean kernel.

The audit covers 3,514 declarations across 346 modules, counting the aggregate and proof-valued projections. It excludes internal generated declarations without source ranges. The kernel replay also checks imports. The [review of the embedding](../reviews/probes.md) and [review of the probe criteria](../reviews/character.md) check the mathematical meaning of the definitions separately.

## The candidate in Q008

[The construction](FrontierResearch/SimpleGeneral/Build.lean) gives an
inhabited reader. [The guard](FrontierResearch/SimpleGeneral/Pin.lean)
and [the witness](FrontierResearch/SimpleGeneral/Equations.lean#L117)
prove both directions of encoded agreement and an original disagreement
at this closed candidate, for every common arity of at least two.
The [ordinary proof](../research/claims/C204.md) and
[Lean theorem](FrontierResearch/SimpleGeneral/Answer.lean#L29) use the
same closed X at every arity above one. [The syntax check](FrontierResearch/SimpleGeneral/Shape.lean)
uses every binder and counts 0,0,1,1 η-redexes on the four inputs.
[Parsing](FrontierResearch/SimpleGeneral/Parse.lean#L130),
[closed representatives](FrontierResearch/SimpleGeneral/Support.lean),
and [the auxiliary test](FrontierResearch/SimpleGeneral/Replay.lean)
give [Simple](FrontierResearch/SimpleGeneral/Transfer.lean#L122).
The [strict implication](FrontierResearch/SimpleGeneral/Answer.lean#L60)
uses the existing definitions. The [controls](FrontierResearch/SimpleGeneral/Answer.lean#L69)
include a recoverable candidate with the same order and the unary boundary.
[No closed candidate with a head normal form](FrontierResearch/SimpleGeneral/Answer.lean#L107)
can pass Simple. In particular [a deed cannot be that candidate](FrontierResearch/SimpleGeneral/Answer.lean#L125).
The [negative result for deed probes](FrontierResearch/SimpleGeneral/Answer.lean#L48)
restricts the observations.

## One candidate for the free-tail family

[Issue 84](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/84) asks about recovery at a fixed candidate.
[Simple81.oneDeed](FrontierResearch/Simple81/Answer.lean) gives a single η-free deed for any closed X and common arity n+2.
It reproduces the original bit on all four-site expansions of the
[specified bodies](FrontierResearch/Simple81/Bodies.lean).
[Reflection](FrontierResearch/Simple81/Reduce.lean) works for divergent programs too.
See [C200](../research/claims/C200.md) for the proof and limits.
[Vector.tests](FrontierResearch/Simple81/Table.lean#L32) and
[Vector.excluded](FrontierResearch/Simple81/Table.lean#L65) certify the
lower-order witnesses and both directions of 77 separations.
[Vector.counts](FrontierResearch/Simple81/Table.lean#L85) checks the
counts independently of the [Python experiment](../experiments/records/E003.md).
[Vector.normalizedIff](FrontierResearch/Simple81/Boundary.lean#L10)
connects each raw test to its normalized equation at the same probe.
[Length.separation](FrontierResearch/Simple81/Boundary.lean#L72) and
[Length.noNF](FrontierResearch/Simple81/Boundary.lean#L42) rule out
separations among the four survivors when the first reading on three
fresh names has a β-normal form. See [C201](../research/claims/C201.md)
for the stronger growth condition and its limit.
[Vector.isolate](FrontierResearch/Simple81/Direct.lean#L61) adds a
third test. The three η-free deeds together accept just 0001
over arbitrary finite depths. [C202](../research/claims/C202.md)
explains the divergent rigid row.
[Vector.competitors](FrontierResearch/Simple81/Exact.lean#L41) proves
separation **in both directions** against any other vector.
[Vector.comparison](FrontierResearch/Simple81/Exact.lean#L57) gives
the two inclusion equivalences on normalized codes.
See [C203](../research/claims/C203.md) for the added replacement test.

## Existence, reuse and recognition

[Observations](FrontierResearch/Observations.lean) gives four short entry points.
For the stronger existence theorem start with [the strategy and finite transcript](FrontierResearch/Certificate/Protocol.lean#L18). The two domain predicates differ. The [one-class promise](FrontierResearch/Existence/Matrix.lean#L38) requires every binder to occur. The [two-test optimum](FrontierResearch/Certificate/Answer.lean#L23) permits unused binders and compares against all clean pairs.
Here `n+2` is the actual arity. Original solutions are always closed.

| Question | Statements to read |
| --- | --- |
| Can a fixed list decide existence? | [Raw collision](FrontierResearch/Observations.lean#L12), [matrix](FrontierResearch/Existence/Matrix.lean#L67), [count](FrontierResearch/Existence/Count.lean#L73) |
| What if the next test depends on the replies? | [Finite trees](FrontierResearch/Existence/Adaptive.lean#L80), [all replies](FrontierResearch/Observations.lean#L19), [certificate criterion](FrontierResearch/Existence/Certificates.lean#L65), [genuine inputs](FrontierResearch/Certificate/Genuine.lean#L45) |
| When can X serve as its own test? | [Equivalence](FrontierResearch/Reuse/Answer.lean#L74), [different marker lists and lengths](FrontierResearch/Observations.lean#L33), [rigid counterexample](FrontierResearch/Reuse/Controls.lean#L60) |
| How hard is checking a candidate and probe together? | [Totality reduction](FrontierResearch/Hierarchy/Reduction.lean#L19), [point bound](FrontierResearch/Hierarchy/Bounds.lean#L53), [stage tests](FrontierResearch/Hierarchy/Primitive.lean#L47), [machine interpretation](../research/claims/C067.md) |
| How hard is comparing two sets of encoded solutions? | [One η-redex](FrontierResearch/Hierarchy/PointComparison.lean#L33), [totality reduction](FrontierResearch/Hierarchy/PointComparison.lean#L253), [ordinary interpretation](../research/claims/C068.md) |
| Can an exact probe require a different first reading? | [Exact quotient](FrontierResearch/Hierarchy/PointKernel.lean#L114), [agreement on normal inputs](FrontierResearch/Hierarchy/PointForms.lean#L386), [separation](FrontierResearch/Hierarchy/PointSlot.lean#L84) |
| Which candidates work at all common arities ≥ 2? | [Arity transfer](FrontierResearch/Hierarchy/PointArity.lean#L102), [arbitrary evaluation obstruction](FrontierResearch/Hierarchy/PointGuard.lean#L160) |
| Can a single normal identity restrict the first reading? | [Conditional merger](FrontierResearch/Hierarchy/PointMerge.lean#L196), [specification](FrontierResearch/Hierarchy/PointPin.lean#L102), [failure on the whole set](FrontierResearch/Hierarchy/PointPin.lean#L128) |
| What can be ruled out by two open comparisons? | [Interpolation](FrontierResearch/Hierarchy/PointInterpolate.lean#L97), [necessary law](FrontierResearch/Hierarchy/PointTerminal.lean#L236), [two tests](FrontierResearch/Hierarchy/PointTerminal.lean#L265) |
| What about all normal contexts? | [Necessity](FrontierResearch/Hierarchy/PointContexts.lean#L110), [simplification](FrontierResearch/Hierarchy/PointCriterion.lean#L39), [bound](FrontierResearch/Hierarchy/PointCriterion.lean#L54), [reduction](FrontierResearch/Hierarchy/PointCriterion.lean#L118) |
| When can a different first reading preserve a positive equation? | [Ground model](FrontierResearch/Hierarchy/PointModel.lean#L116), [one-argument transfer](FrontierResearch/Hierarchy/PointGround.lean#L113), [closed identifications](FrontierResearch/Hierarchy/PointGroundReader.lean#L141) |
| What if the first reading must equal X? | [Criterion on the reduction image](FrontierResearch/Hierarchy/PointFixed.lean#L124), [uniform map](FrontierResearch/Hierarchy/PointSchedule.lean#L96), [upper bound](FrontierResearch/Hierarchy/PointSchedule.lean#L130), [ordinary interpretation](../research/claims/C084.md) |
| Which applications can be separated in a normal identity? | [Selection](FrontierResearch/Hierarchy/PointRoute.lean#L49), [necessity](FrontierResearch/Hierarchy/PointSplit.lean#L53), [equivalent rule](FrontierResearch/Hierarchy/PointSplit.lean#L129) |
| What if the arguments are built from repeated free names? | [Normal data contexts](FrontierResearch/Hierarchy/PointPair.lean#L60), [independence at abstractions](FrontierResearch/Hierarchy/PointForest.lean#L177) |
| Which open laws have a common reflecting solution? | [Reader](FrontierResearch/Hierarchy/PointTransfer.lean#L77), [projected laws](FrontierResearch/Hierarchy/PointEdges.lean#L159), [packed inclusion](FrontierResearch/Hierarchy/PointLaw.lean#L108), [common consequences](FrontierResearch/Hierarchy/PointInitial.lean#L54) |
| What if the heads agree but the argument counts differ? | [Common solutions](FrontierResearch/Hierarchy/PointPositive.lean#L16), [lower orders](FrontierResearch/Hierarchy/PointPositive.lean#L22), [single deed](FrontierResearch/Hierarchy/PointPositive.lean#L46), [transfer](FrontierResearch/Hierarchy/PointPositive.lean#L65) |
| Can a call be hidden under a local lambda? | [Data slots](FrontierResearch/Hierarchy/PointInner.lean#L10), [two alternatives](FrontierResearch/Hierarchy/PointDepend.lean#L51), [erasure](FrontierResearch/Hierarchy/PointErase.lean#L126), [constancy example](FrontierResearch/Hierarchy/PointHidden.lean#L40) |
| Can the typed readers separate all recoverable examples? | [Reflection of the diagonal](FrontierResearch/Hierarchy/PointBar.lean#L26), [exact deed](FrontierResearch/Hierarchy/PointAccept.lean#L57), [required first reading](FrontierResearch/Hierarchy/PointSpill.lean#L45), [strict inclusion](FrontierResearch/Hierarchy/PointSpill.lean#L66) |
| Which erasures can be combined under binders? | [Smaller scopes](FrontierResearch/Hierarchy/PointDisappear.lean#L77), [open perpendicular lines](FrontierResearch/Hierarchy/PointPerpendicular.lean#L132), [final padding](FrontierResearch/Hierarchy/PointTerminalEta.lean#L70), [encoded tests](FrontierResearch/Hierarchy/PointPackedErase.lean#L115) |
| What must a false comparison generate? | [Frozen tags](FrontierResearch/Hierarchy/PointPersistence.lean#L70), [simultaneous persistence](FrontierResearch/Hierarchy/PointUbiquity.lean#L105), [literal generation](FrontierResearch/Hierarchy/PointCircuit.lean#L94), [encoded inclusion](FrontierResearch/Hierarchy/PointLiteral.lean#L53) |
| How many probes suffice for a known omission? | [Marker readings](FrontierResearch/Hierarchy/PointOpposed.lean#L38), [frozen target](FrontierResearch/Hierarchy/PointTwins.lean#L13), [arbitrary target](FrontierResearch/Hierarchy/PointLiteral.lean#L20), [finite list](FrontierResearch/Hierarchy/PointLiteral.lean#L90), [sharpness](FrontierResearch/Hierarchy/PointNeedTwo.lean#L69) |
| Can one β-equation test agreement at some numeral? | [Closed merger](FrontierResearch/Hierarchy/PointEquate.lean#L54), [kernel for open streams](FrontierResearch/Hierarchy/PointEquate.lean#L66), [disjunction](FrontierResearch/Hierarchy/PointCountable.lean#L28), [templates](FrontierResearch/Hierarchy/PointCountable.lean#L73) |
| How can a comparison test data under a rigid head? | [Synchronous orbits](FrontierResearch/Hierarchy/PointOrbit.lean#L49), [return test](FrontierResearch/Hierarchy/PointPeriodic.lean#L54), [nested law](FrontierResearch/Hierarchy/PointSignal.lean#L82), [one deed](FrontierResearch/Hierarchy/PointSound.lean#L45), [inclusion](FrontierResearch/Hierarchy/PointSound.lean#L100) |
| When does equational reasoning preserve β from a chosen region? | [Context criterion](FrontierResearch/Hierarchy/PointContextProof.lean#L99), [applied variable](FrontierResearch/Hierarchy/PointAppliedName.lean#L71), [erasure certificates](FrontierResearch/Hierarchy/PointContextErase.lean#L102) |
| Which open pairs are identified by a reversible tape? | [Exact walks](FrontierResearch/Hierarchy/PointReversible.lean#L122), [separate projections](FrontierResearch/Hierarchy/PointReversible.lean#L207) |
| How hard can comparison be with a fixed equation, even at arity one? | [Closed programs](FrontierResearch/Hierarchy/PointOneTest.lean#L110), [all rows](FrontierResearch/Hierarchy/PointFixedRows.lean#L76), [syntax](FrontierResearch/Hierarchy/PointOneShape.lean#L85), [encoded problems](FrontierResearch/Hierarchy/PointOnePrograms.lean#L36), [reduction](FrontierResearch/Hierarchy/PointOneReduction.lean#L31) |
| Can inserting an expansion hide disagreement at a prescribed spine? | [Reflection](FrontierResearch/Hierarchy/PointUndoPad.lean#L92), [two samples](FrontierResearch/Hierarchy/PointSpineRegion.lean#L52), [derivations](FrontierResearch/Hierarchy/PointAtDepth.lean#L48), [erasure application](FrontierResearch/Hierarchy/PointSpineErasure.lean#L42) |
| Can a single deed retain a rigid X? | [One exact row](FrontierResearch/Hierarchy/PointRigidRow.lean#L57), [exceptions](FrontierResearch/Hierarchy/PointFresh.lean#L10), [reflection](FrontierResearch/Hierarchy/PointStock.lean#L40) |
| Can one rigid output reveal each numeral comparison? | [Two fixed terms](FrontierResearch/Hierarchy/PointCubeTest.lean#L34), [controller](FrontierResearch/Hierarchy/PointDispatchCube.lean#L18), [translation](FrontierResearch/Hierarchy/PointMovement.lean#L33), [state equality](FrontierResearch/Hierarchy/PointRebuild.lean#L50) |
| When can different rigid terms receive independent substitutions? | [One-sided equations](FrontierResearch/Hierarchy/PointPresent.lean#L79), [support](FrontierResearch/Hierarchy/PointSupport.lean#L113), [renamings](FrontierResearch/Hierarchy/PointColors.lean#L77), [arbitrary substitutions](FrontierResearch/Hierarchy/PointColors.lean#L123) |
| What if two calls share a parameter? | [Independent copies or erasure](FrontierResearch/Hierarchy/PointCopies.lean#L57), [three laws](FrontierResearch/Hierarchy/PointSharing.lean#L77), [period of an expansion](FrontierResearch/Hierarchy/PointRotationEta.lean#L72), [test on a quotient](FrontierResearch/Hierarchy/PointLook.lean#L52) |
| Can a program recognize just one side? | [Candidates](FrontierResearch/Semidecision/Diagonal.lean#L35), [sufficiency](FrontierResearch/Semidecision/Probes.lean#L22), [insufficiency](FrontierResearch/Semidecision/Answer.lean#L21), [both failures at I](FrontierResearch/Observations.lean#L39) |

[The verifier](FrontierResearch/Semidecision/Verify.lean#L114) checks a finite
witness of insufficiency when the candidate separates inputs. To try
one, save this example as a Lean file and run `lake env lean` on it
from the built formal directory.

```lean
import FrontierResearch
open FrontierResearch FrontierResearch.T FrontierResearch.Semi
def beta : Step := .contract .idle .idle
def matchAtI : Script := ([beta,beta],[beta,.app beta beta,beta])
#eval verify true 2 (markers 2) constI (v 0) (ap (v 0) (v 0)) matchAtI
#eval verify true 2 (markers 2) constI (v 0) (ap (v 0) (v 0)) ([],[])
```

The expected values are `true` and `false`. The constant probe returns
I on both bodies. The empty script fails to establish that equality.
Take Ω as the separating candidate. The checker needs only the probe,
the two bodies and the scripts once separation has been proved.
The ordinary semidecision argument and quantifier bounds are in
[C061](../research/claims/C061.md).

## Read the earlier statements

For [Theorem 10](FrontierResearch/Information.lean#L158), m,n are the actual positive arities. The `slots` function reverses each prefix for de Bruijn indices. For the fixed-arity results below, n+1 or n+2 is the actual arity. The marker assumption includes distinctness, closedness, normality and either η-freedom or a decoder. All equality judgments use β-conversion.

| Question | Entry points |
| --- | --- |
| How much information does a test need? | [Same bits](FrontierResearch/Information.lean#L85), [one free occurrence](FrontierResearch/Information.lean#L52), [raw translator](FrontierResearch/Reading.lean#L11) |
| Does the full set determine membership at X? | [Point](FrontierResearch/Candidates.lean#L11), [criterion](FrontierResearch/Candidates.lean#L60), [finite loss](FrontierResearch/Candidates.lean#L165) |
| Which divergent examples work? | [Two actual deeds](FrontierResearch/Reading.lean#L37), [both answers at every positive order](FrontierResearch/Reading.lean#L53) |
| Can sufficiency be decided? | [Decision program](FrontierResearch/Diagonal.lean#L50), [dichotomy](FrontierResearch/Diagonal.lean#L152), [η-free deeds at I](FrontierResearch/Diagonal.lean#L181), [candidate problem](FrontierResearch/Diagonal.lean#L195) |

The graph criterion is semantic. The decision dichotomy compares all ordered pairs of terms in the chosen class, including the diagonal. The decision proof uses the [syntax code](FrontierResearch/Recursors.lean#L13), its [injectivity](FrontierResearch/Recursors.lean#L45) and a [computable wrapper](FrontierResearch/Diagonal.lean#L44). Lean proves that no such λ-program exists. The paper separately uses Scott's theorem for ordinary recursive undecidability.

## Start with the change of argument

[Probe.translation](FrontierResearch/Translator.lean#L38) chooses T and U
once for an admissible marker list of length n+1. For any closed X,
the probe T X is closed. The theorem gives its injectivity, the equation
D(F)(T X) =β U(F X) and the exact two-sided test for all clean bodies.

- [Embedding](FrontierResearch/Embedding.lean#L121) works at scope n. Apply one closed operator to the n-fold abstraction of each value. It reflects beta equality and preserves every clean variable-headed normal operation.
- [Singleton](FrontierResearch/Singleton.lean) also covers open X by choosing a scope that includes its free variables. [ProbeLimits](FrontierResearch/ProbeLimits.lean#L461) rules out finite lists with only finite-order second readings at the identity.
- [Samples](FrontierResearch/Samples.lean#L49) reduces the main lemma to three exact program rules. [Conservation](FrontierResearch/Conservation.lean) and [Budget](FrontierResearch/Budget.lean#L270) prove reflection under unrestricted beta reduction.
- [Dispatch](FrontierResearch/Dispatch.lean#L125) supplies the rules by literal generation and extraction. The programs use Scott codes for syntax, including terms with no normal form. Lean proves existence and the exact reduction laws. The repository does not extract a runnable translator.
- [conditionsInsufficient](FrontierResearch/Control.lean#L28) shows why those necessary conditions on readings cannot characterize sufficient probes. A constant table meeting all three gives the same bit on a reflexive equation and a pair of distinct projections.

## Two variants

The earlier 877 entries keep their exact axiom sets. The following
modules share the syntax and marker library. The two [classifications](../reviews/variants.md)
make different assumptions. [slots](FrontierResearch/Classification.lean#L10)
reverses source order for de Bruijn indexing. At length d + 1 the first
source marker is at index d.

- [OpenInputs.classification](FrontierResearch/OpenInputs/Classification.lean#L201)
  concerns raw wrappers over fixed parameters under β. The five modules
  add 29 theorems. [Tests](FrontierResearch/OpenInputs/Classification.lean#L11)
  distinguishes closed probes from the extension by U z with U closed.
  [Scope and examples](../notes/open-inputs.md)
- [BetaEta.classification](FrontierResearch/BetaEta/Variant.lean#L639)
  concerns closed inputs with βη equality at both equations. It counts
  tail binders. [test_iff](FrontierResearch/BetaEta/Variant.lean#L698)
  decides inclusion of the closed encoded sets at one common arity.
  [The native module](FrontierResearch/BetaEta/Variant.lean) adds 62
  theorems. [Guide and limits](FrontierResearch/BetaEta/Variant.lean.md)

## Which probes suffice?

- [binaryCriterion](FrontierResearch/ProbeBinary.lean#L219) starts with two slots at I. [localCriterion](FrontierResearch/ProbeLocal.lean#L69) tests the unique induced action by positive laws at all larger arities too.
- [seenIff](FrontierResearch/ProbeStates.lean#L89) proves that the generated values are exact. Use [singleCriterion](FrontierResearch/ProbeFamily.lean#L104) for any candidate and positive arity.
- [familyCriterion](FrontierResearch/ProbeFamily.lean#L31) treats indexed families, including infinite ones. Use [listCriterion](FrontierResearch/ProbeFamily.lean#L57) with `safeBodies` for whole inputs or `allBodies` for the body restriction. Both results use [covarianceIff](FrontierResearch/ProbeRelabel.lean#L98).
- [valueInsufficient](FrontierResearch/ProbeValue.lean#L24) and [leftUnitInsufficient](FrontierResearch/ProbeValue.lean#L46) give closed controls. The certificates are mathematical and entail no decision procedure.

### Two probes at the identity

[The binary example](FrontierResearch/FiniteMember/Answer.lean#L45)
uses the two projection markers. [twoProbes](FrontierResearch/FiniteMember/Answer.lean#L32)
gives the same pair for both input classes at any fixed arity ≥ 2
and admissible shared markers. [answer](FrontierResearch/FiniteMember/Answer.lean#L65)
refutes the assertion about all finite lists. [Sufficient](FrontierResearch/ProbeLimits.lean#L455)
allows an arbitrary function of the equality bits.

- [markedRow](FrontierResearch/FiniteMember/Realization.lean#L55) adds one test for a bare variable to equality under any finite substitution.
- [markedProbe](FrontierResearch/FiniteMember/Realization.lean#L67) closes each test with the marker decoder.
- [either](FrontierResearch/FiniteMember/Pair.lean#L37) gives OR. [alone](FrontierResearch/FiniteMember/Pair.lean#L75) gives the individual failures on whole inputs.

### When each probe must be a deed

[Theorem 9](../output/pdf/tlca24.pdf#page=38) keeps both probes in
βη-normal form with exactly one leading lambda. Their applications
can still diverge.

- [binary](FrontierResearch/DeedProbe/Pair.lean#L43) starts with two projections. Both give I on I,I.
- [common](FrontierResearch/DeedProbe/Reset.lean#L104) gives a list of βη-normal arguments for any finite list of closed β-normal markers.
- [simulation](FrontierResearch/DeedProbe/Answer.lean#L12) matches all the marker readings of any closed probe. [sameBit](FrontierResearch/DeedProbe/Wrap.lean#L66) transfers each test.
- [twoDeeds](FrontierResearch/DeedProbe/Answer.lean#L19) retains both refinements and both singleton failures. [answer](FrontierResearch/DeedProbe/Answer.lean#L38) refutes the universal statement on each domain.
- [mixed](FrontierResearch/DeedProbe/Answer.lean#L45) tests different shapes. [noUniformDeed](FrontierResearch/DeedProbe/Answer.lean#L55) rules out matching the constant-Ω program on all closed βη-normal arguments at once.

## Run the inclusion test

[Graph.includes](FrontierResearch/Decision.lean#L64) takes bodies P, Q, U, W.
Use the same exact positive arity, eta-free beta-normal neutral bodies
scoped over that prefix and shared admissible markers. The caller supplies
those hypotheses to [includes_iff](FrontierResearch/Decision.lean#L70).
The Boolean program only takes the syntax. Its answer outside this
domain has no specification. The natural number labels can grow rapidly.

After building, save this example in a file and use `lake env lean` from
the formal directory. Index 0 denotes the last argument b in λab.

```lean
import FrontierResearch.Decision
open FrontierResearch FrontierResearch.T FrontierResearch.Graph
def p := ap (v 0) (v 1)
def q := ap (v 0) ident
#eval includes p q (ap p ident) (ap q ident)  -- true
#eval includes (ap p ident) (ap q ident) p q  -- false
#eval equivalent p q q p                      -- true
#eval includes (v 1) (v 1) (v 0) (v 1)         -- false
```

[CompileGraph](FrontierResearch/CompileGraph.lean) labels syntax and records
the applications. [Partition](FrontierResearch/Partition.lean) closes the
forced equalities. [Realize](FrontierResearch/Realize.lean) turns a surviving
difference into a closed counterexample in the proof. Neither that existence
proof nor the inverse lookup of syntax runs in the program.

## Start with the classification

[Classification](FrontierResearch/Classification.lean) uses m,n **tail**
binders. The source lengths are m+1 and n+1. The first physical marker
has index zero in the source sequence and indices m,n in the bodies.
The proof only needs admissibility for the left length. When the lengths
differ, the encoded equalities in the counterexample are reflexive for
any markers. Require admissibility at both lengths when calling them deeds.

- [cleanBodies, cleanInputs, general](FrontierResearch/Classification.lean#L43)
  compare all answers for two pairs with the same ordered lengths.
- [relation](FrontierResearch/Relation.lean) identifies the information in the closed answers.
- [bodyInclusion](FrontierResearch/Finite.lean#L113) and [the count](FrontierResearch/OneEta.lean)
  state the positive condition and measure the counterexample in [equation](FrontierResearch/Universal.lean#L195).
- [Inverse](FrontierResearch/Inverse.lean) includes open wrappers and the exact arity ambiguity.
- [Church](FrontierResearch/Church.lean) supplies closed decoders for the standard positive numerals.
  The marker separation field accepts eta freedom or a closed decoder.
  Distinctness and closed beta normality are still checked.

## A divergent example

Feed the equation x =β Ω, with Ω = (λz.z z)(λz.z z), to
[the loss construction](FrontierResearch/Universal.lean#L195).
At any common arity above one it gives two equations sharing a side.
Their closed encoded solutions coincide. One original has exactly the
beta class of λp.p I Ω as its closed solutions. The other has none.
Applying the pair to λab.b retrieves Ω. This tests why a proof restricted
to normalizing candidates would miss solutions.

## Read the statements

| Question | Declaration and scope |
| --- | --- |
| What is equality? | [beta_iff](FrontierResearch/Beta.lean#L131) relates parallel joins to the least beta congruence, including under lambdas. |
| What is an input? | [Input, Deed and Markers](FrontierResearch/Normal.lean#L13) use de Bruijn syntax. Index 0 denotes the innermost binder. [normalize](FrontierResearch/Normal.lean#L106) gives the actual deed. [injective](FrontierResearch/Normal.lean#L187) fixes arity and marker list. |
| Which test reads the slots? | [generic](FrontierResearch/Recovery.lean), [viaReads and identityDecoder](FrontierResearch/Criteria.lean) and [selectors](FrontierResearch/Normal.lean#L33). [decoder](FrontierResearch/Decoder.lean#L144) now proves existence for every admissible marker family. |
| Is one occurrence enough? | [oneFree](FrontierResearch/Sharp.lean#L63) applies a closed term to one free variable. |
| How many closed tests? | [fixedTests](FrontierResearch/Fixed.lean#L139) quantifies over inputs after defining both closed tests. [optimal](FrontierResearch/Optimal.lean#L77) defeats any single test at the identity even if one reverses its bit. |
| Do all answers suffice? | [Determines](FrontierResearch/Rows.lean#L190) compares four inputs. [classification](FrontierResearch/Rows.lean#L206) gives the exact arity boundary. [counterexample](FrontierResearch/Rows.lean#L172) hides the identity class versus none. |
| Can the loss be arbitrary? | [universal](FrontierResearch/Universal.lean#L175) supplies full inputs and normalized deeds. [equation](FrontierResearch/Universal.lean#L195) quantifies over arbitrary terms with at most one free variable. [packInj and controls](FrontierResearch/Universal.lean#L215) check reflection, rejection and acceptance. |
| What if inputs are eta-free? | [binary](FrontierResearch/Finite.lean#L100) and [normalizedRecovery](FrontierResearch/Finite.lean#L132) answer [Q002](../research/questions/Q002.md) positively. [inclusion](FrontierResearch/Finite.lean#L123) requires only one direction of implication. |
| How much can a closed probe reproduce? | [finite](FrontierResearch/Finite.lean#L23) preserves all beta equalities and inequalities of a finite family of eta-free neutral normal forms. [profile](FrontierResearch/Finite.lean#L68) realizes the pattern at a closed probe. |
| Can the probe always keep the candidate in slot one? | [mustMove](FrontierResearch/Boundary.lean#L49) proves it sometimes has to change. [strict](FrontierResearch/Boundary.lean#L10) gives proper inclusion with a shared original solution. |

## Proof dependencies

- [Syntax](FrontierResearch/Syntax.lean), [Table](FrontierResearch/Table.lean) and [Recovery](FrontierResearch/Recovery.lean) implement simultaneous capture-free substitution, projection selection, and opening and closing the tail binders.
- [Uniform](FrontierResearch/Uniform.lean) lifts reductions through tags and bounds parallel rounds. [Criteria](FrontierResearch/Criteria.lean#L38) states the proof-length certificate for the unreduced code. [Stable](FrontierResearch/Stable.lean) derives the earlier bounded normal-form criterion from the stronger [oneTag](FrontierResearch/Fixed.lean).
- [Basis.complete](FrontierResearch/Basis.lean#L44) and [Programs.enumeration](FrontierResearch/Queue.lean#L139) supply all closed terms up to beta conversion. [Plotkin.witness](FrontierResearch/Plotkin.lean#L149) uses the stream. [Trace.separate](FrontierResearch/Trace.lean#L382) rules out a common reduct at a fresh variable. These are internal constructions.
- [Compiler](FrontierResearch/Compiler.lean) guards every application under binders. [Rows.cancel](FrontierResearch/Rows.lean#L50) decomposes rigid applications. [Universal.atRigid](FrontierResearch/Universal.lean#L80) gives an exact equivalence, including both directions of the reduction.

## Standalone check

```sh
python3 scripts/standalone.py --check
```

The [builder](../scripts/standalone.py) traverses the import graph once, strips the local imports and emits the same definitions and proofs in dependency order. It fails on an unknown, cyclic or omitted module. The command checks the generated file in isolation with warnings as errors, then replays its compiled module. Run `python3 scripts/standalone.py > TLCA24.lean` outside the tracked source paths to save a copy. With the release file and Lean 4.33.1 the command `lean -DwarningAsError=true TLCA24.lean` checks it without Python or Lake.

## How to read the eta-free proof

1. [Observer](FrontierResearch/Observer.lean) and [Inspect](FrontierResearch/Inspect.lean) implement passive names, stacks and classifications. [Opening](FrontierResearch/Opening.lean#L123) proves that two names jointly recover the source of an opening.
2. [Discriminate](FrontierResearch/Discriminate.lean#L85) inducts on rank and on the remaining number of openings. [presentationUnique](FrontierResearch/Discriminate.lean#L98) derives uniqueness from this classifier. [Decoder](FrontierResearch/Decoder.lean#L59) proves that a template with an active head can be inspected whenever smaller arguments with spare names behave passively.
3. [Machine.realize](FrontierResearch/Machine.lean#L81) constructs closed states by self application. [Labels](FrontierResearch/Labels.lean) assigns numbers to beta classes by classical choice. [Collapse](FrontierResearch/Collapse.lean#L198) shows that every sufficiently large table reproduces each top-level class.
4. [Finite](FrontierResearch/Finite.lean) takes a common bound, forms one probe and removes the residual binders. The paper defines the encoded sets using the raw code. [codes](FrontierResearch/Finite.lean#L107) proves that normalizing each code leaves membership unchanged at every probe. [recovery](FrontierResearch/Finite.lean#L90) uses raw codes and [inclusion](FrontierResearch/Finite.lean#L123) uses normalized codes. The scope and controls are in [Boundary](FrontierResearch/Boundary.lean).
