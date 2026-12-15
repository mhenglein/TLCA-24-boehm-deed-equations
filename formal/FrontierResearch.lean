import FrontierResearch.Stable
import FrontierResearch.Optimal
import FrontierResearch.Eta
import FrontierResearch.Church
import FrontierResearch.Classification
import FrontierResearch.Decision
import FrontierResearch.Translator
import FrontierResearch.ProbeValue
import FrontierResearch.OpenInputs.Hidden
import FrontierResearch.BetaEta.Variant
import FrontierResearch.DeedProbe.Answer
import FrontierResearch.Information
import FrontierResearch.Divergence
import FrontierResearch.Diagonal
import FrontierResearch.Reading
import FrontierResearch.Observations
import FrontierResearch.Certificate.Answer
import FrontierResearch.Certificate.Genuine
import FrontierResearch.Hierarchy.Bounds
import FrontierResearch.Hierarchy.PointComparison
import FrontierResearch.Hierarchy.PointSlot
import FrontierResearch.Hierarchy.PointGuard
import FrontierResearch.Hierarchy.PointCriterion
import FrontierResearch.Hierarchy.PointSchedule
import FrontierResearch.Hierarchy.PointSplit
import FrontierResearch.Hierarchy.PointForest
import FrontierResearch.Hierarchy.PointLaw
import FrontierResearch.Hierarchy.PointInitial
import FrontierResearch.Hierarchy.PointPositive
import FrontierResearch.Hierarchy.PointDepend
import FrontierResearch.Hierarchy.PointSpill
import FrontierResearch.Hierarchy.PointPackedErase
import FrontierResearch.Hierarchy.PointNeedTwo
import FrontierResearch.Hierarchy.PointCountable
import FrontierResearch.Hierarchy.PointSound
import FrontierResearch.Hierarchy.PointLook
import FrontierResearch.Hierarchy.PointSharing
import FrontierResearch.Hierarchy.PointCubeTest
import FrontierResearch.Hierarchy.PointRigidRow
import FrontierResearch.Hierarchy.PointContextErase
import FrontierResearch.Hierarchy.PointSpineErasure
import FrontierResearch.Hierarchy.PointOneReduction
import FrontierResearch.Hierarchy.PointReversible
import FrontierResearch.Simple81.Exact
import FrontierResearch.SimpleGeneral.Equations
import FrontierResearch.SimpleGeneral.Replay
import FrontierResearch.SimpleGeneral.Support

/-!
## Reading the results

Read the statements before following their proof dependencies.
The arities in Classification are m+1 and n+1. The later lower bounds
use n+2, and count the first argument among the prefix variables.

* Classification.lean and Translator.lean give the boundary and the
  uniform translator. Universal.lean builds the loss example.
* Reading.lean and Observations.lean distinguish recovery at one X,
  reusing X itself, and deciding whether any solution exists.
* Certificate/Answer.lean proves the two-test optimum on the full
  clean class. Certificate/Genuine.lean rules out even adaptive
  termination on the smaller zero-or-one-class promise.
* Hierarchy/Reduction.lean reduces totality with X and the probe
  both varying. Hierarchy/Bounds.lean gives the quantifiers for
  recovery at X from the entire solution set. PointComparison.lean
  isolates the complexity of a single premise of that test.
  PointSlot.lean separates recovery from keeping the first entry.
  PointArity.lean reduces all higher arities to two. PointGuard.lean
  excludes exact tests of unguarded thunk evaluation. PointMerge.lean
  and PointCoupled.lean realize a conditional law. PointColour.lean
  and PointPin.lean use a single identity to rule out recovery at
  this reader for all closed probes. PointInterpolate.lean and
  PointTerminal.lean exclude any nontrivial implementation of the
  same law on abstractions. PointContexts.lean extends this test
  to certified equations. PointCriterion.lean reduces these to
  normal contexts and proves the bounds for that necessary condition.
  PointGround.lean transfers node comparisons with no outer locals.
  PointGroundReader.lean gives full recovery for closed sample streams.
  PointSchedule.lean reduces boundedness of every column to recovery
  when the probes must retain X in the first slot. PointSplit.lean
  gives an equivalent syntactic form of the necessary condition,
  separating calls by the head of their first argument. PointForest.lean
  makes distinct application trees independent at abstraction values.
  PointTransfer.lean reflects equalities through typed readers.
  PointEdges.lean realizes finite open laws with a shared projection.
  PointLaw.lean transfers inclusion for the packed pair equations.
  PointInitial.lean tests their common consequences at one reader.
  PointPositive.lean tests consequences at or above the shorter
  root length, including equations with unequal numbers of arguments.
  PointDepend.lean follows a call under a local binder. It proves
  either independence outside or erasure at the inner expression.
  PointSpill.lean shows that even at a recoverable candidate some
  separations require going beyond both typed reader grammars.
  PointPerpendicular.lean verifies simultaneous erasure in the
  open term model. PointUniformErase.lean and PointTerminalEta.lean
  handle changes of syntax and erasure of a final marked argument.
  PointPackedErase.lean treats the corresponding encoded tests.
  PointTwins.lean derives persistence of every frozen subterm
  on both sides of a lost comparison. PointLiteral.lean forces
  every reduct of both terms to generate all closed terms.
  PointNeedTwo.lean shows why two probes may be necessary
  when only the left residual has an omission guarantee.
  PointEquate.lean realizes an exact quotient for open stream
  arguments. PointCountable.lean expresses agreement at some
  numeral by one equation in two arbitrary programs.
  PointSound.lean gives an exact deed for the common
  consequences of an open law with a saturated inner call.
  PointRotationEta.lean tests its periodicity construction
  through a one-step expansion. PointLook.lean tests both
  representatives of a conditionally merged class.
  PointColors.lean characterizes independent renamings of
  rigid arguments. PointSharing.lean deduces the alternative
  between arbitrary parameters and an erased final slot.
  PointCubeTest.lean tests each numeral comparison using
  only the numeral and a single rigid output.
  PointRigidRow.lean gives one exact deed retaining any
  closed rigid first reading on all normal comparisons.
  PointContextProof.lean reduces a context test to extra
  applications of each axiom. PointContextErase.lean checks
  the erasure criterion at an applied free name.
  PointUndoPad.lean reflects a long expansion at a prescribed
  spine. PointSpineErasure.lean checks the corresponding
  criterion for equations at that depth.
  PointOneReduction.lean reduces totality to inclusion and
  equality of solution sets with one fixed equation, including
  inputs with a single prefix binder.
  PointReversible.lean gives an exact quotient by reversible
  transitions between open terms, including one law with
  separate projections to its parameters.
* Simple81/Answer.lean reproduces the original answer on all four-site
  expansions of the free-tail example at once, at every closed X.
  Simple81/Table.lean checks the 77 two-way separations of E003.
  Simple81/Boundary.lean gives a necessary condition on every
  separating probe between the four survivors. Simple81/Direct.lean
  proves that three fixed deeds isolate the reference at all depths.
  Simple81/Exact.lean settles both inclusions at the reference.
* SimpleGeneral/Equations.lean constructs the closed candidate and
  checks the loss of individual recovery by two normal equations.
  Replay.lean checks the auxiliary test under the split. Support.lean
  transports the closed-representative condition.
-/
