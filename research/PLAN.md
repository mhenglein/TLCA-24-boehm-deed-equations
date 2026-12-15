# Research plan

This plan records priorities, not assignments. Current ownership belongs in
`STATE.md` and `research/registry.json`.

## Individual recovery at a Simple candidate

[A032](approaches/A032.md) answers [Q008](questions/Q008.md) negatively.
[C204](claims/C204.md) gives a closed Simple X and equal encoded observations
with opposite original answers at X. It uses a different pair from the
[profile comparison](approaches/A031.md). The [proof](../formal/FrontierResearch/SimpleGeneral/Answer.lean#L29)
uses every input binder and counts 0,0,1,1 internal η-redexes.

For [issue 84](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/84)
the complexity gap remains. A proposed stronger necessary condition should
first exclude C204 while allowing recoverable candidates of the same order.
In particular, test whether the guard and final comparison of C204 can
give a uniform family of obstructions without introducing a new universal
quantifier over closed solutions.

## Certificates and the adaptive question

1. [A026](approaches/A026.md) establishes the sharp two-test bound for [a negative family](claims/C063.md) on the full clean class.
2. [A027](approaches/A027.md) resolves [Q007](questions/Q007.md) on genuine equations using [a fixed negative](claims/C065.md).
3. [A028](approaches/A028.md) establishes the [joint complexity classification](claims/C067.md) and separates the machine argument from the Lean reduction.
4. [A029](approaches/A029.md) combines the [article and supplement](../output/pdf/tlca24.pdf),
   [Lean entry point](../formal/FrontierResearch.lean), [review](../reviews/adaptive.md)
   and [reproduction record](../results/adaptive.json).

### Open questions after these results

- Which unsolvable equations have finite certificates on the full clean
  domain? Start with two nontrivial neutral bodies, neither a bare variable.
  A criterion must distinguish C063 from C065 without assuming a query bound.
- Does individual recovery admit a Π⁰₂ test? Try eliminating the last
  universal block in C067 by replacing failure witnesses globally.
  [C069](claims/C069.md) rules out a Π⁰₂ test equivalent to each local
  implication separately. [C071](claims/C071.md) shows that keeping
  the first reading fixed at X can lose information. Try allowing it
  to vary with a finite system of equations and one disequality.
  By [C072](claims/C072.md) the binary case suffices. A Π⁰₃ lower
  bound needs a reduction to X alone, with a positive proof on all
  normal inputs. [C073](claims/C073.md) rules out an uncoupled
  comparison against an arbitrary delayed program. The
  [coupled example](claims/C077.md) fails as well.
  [C079](claims/C079.md) rules out the law itself whenever
  some comparison at an abstraction is rejected. [C080](claims/C080.md)
  gives a necessary rule on normal contexts. It is [Π⁰₂-complete](claims/C081.md).
  [C204](claims/C204.md) shows that this rule misses a failure. A true comparison
  a U = a V [transfers](claims/C082.md). A closed sample stream
  [permits recovery](claims/C083.md) even when [the fixed-first
  problem](claims/C084.md) is Π⁰₃-complete. The guard in C204 uses
  local binders to control changes of the first reading.
  [C085](claims/C085.md) allows separation of calls whose first
  argument has its own head binder. For distinct application
  trees [C086](claims/C086.md) permits independent abstraction
  values. [C087](claims/C087.md) limits this conclusion.
  [C088](claims/C088.md) and [C089](claims/C089.md) produce a
  reflecting assignment for certain finite laws with a local
  name. [C090](claims/C090.md) transfers inclusion for the
  corresponding packed equations. [C091](claims/C091.md) gives
  a single test for common consequences. [C092](claims/C092.md)
  and [C093](claims/C093.md) handle different argument counts
  at a common head above a threshold. [C094](claims/C094.md)
  decides implication there and [C095](claims/C095.md) restricts
  the possible equations in a failure of recovery. Below the
  threshold consider the whole system of constraints obtained by
  cancelling arguments. Can one reduce every failure to changing
  one tail from a variable to its first η-expansion?
  [C096](claims/C096.md) proves an erasure alternative under a
  local binder. Test whether it propagates through longer
  chains without assuming that their parameters are closed.
  [C097](claims/C097.md) rules out using only the two typed
  reader constructions. Seek implementations that can apply
  two general arguments under a guard. [C098](claims/C098.md)
  and [C099](claims/C099.md) give path criteria. [C100](claims/C100.md)
  uses one for a finite list with recognizable patterns.
  [C101](claims/C101.md) obstructs a fixed finite test for an
  erasure law. [C102](claims/C102.md) and [C103](claims/C103.md)
  handle finite lists chosen in advance for one class of laws.
  [C104](claims/C104.md) embeds the original problem among
  solutions. [C105](claims/C105.md) through [C107](claims/C107.md)
  force persistence and universal generation on both residuals
  of a lost comparison. [C108](claims/C108.md) interpolates
  occurrences of arbitrary closed arguments. [C109](claims/C109.md)
  combines finite tests and [C110](claims/C110.md) gives a
  fixed pair for every omission. [C111](claims/C111.md) and
  [C112](claims/C112.md) show that the tests themselves can
  have high complexity within one recoverable theory.
  [C113](claims/C113.md) forces timing dependence in proposed
  reductions. [C114](claims/C114.md) excludes a common rigid
  value from all normal programs in certain environments.
  [C115](claims/C115.md) and [C116](claims/C116.md) cover
  simultaneous calls at arbitrary widths. [C117](claims/C117.md)
  decides all passive consequences and [C118](claims/C118.md)
  handles every normal conclusion for neutral switch laws.
  [C119](claims/C119.md) and [C120](claims/C120.md)
  remove the width limit by a countable disjunction on open
  programs. [C121](claims/C121.md) gives a single translated
  test. [C122](claims/C122.md) realizes all finite membership
  requirements inside recoverable candidates. [C123](claims/C123.md)
  and [C124](claims/C124.md) give a rigid solution with one
  exact deed for a self-call. [C125](claims/C125.md) treats
  a recursive grammar. [C126](claims/C126.md) and
  [C127](claims/C127.md) test independence of rigid
  arguments. [C128](claims/C128.md) and [C129](claims/C129.md)
  handle two distinct calls with shared parameters in a
  system requiring two tests. [C130](claims/C130.md) gives
  independent comparisons at every numeral on one rigid
  output. [C131](claims/C131.md) and [C132](claims/C132.md)
  give an application and a limitation. [C133](claims/C133.md)
  and [C134](claims/C134.md) distinguish existence from
  uniform choice of one rigid retaining probe. [C135](claims/C135.md)
  and [C136](claims/C136.md) decide finite constraints on
  rigid rows. [C137](claims/C137.md) needs an active reading.
  [C138](claims/C138.md) through [C141](claims/C141.md)
  obstruct equational application induction at rigid cores.
  [C142](claims/C142.md) through [C144](claims/C144.md)
  separate closed truth and finite retaining probes from
  unrestricted recovery. Can the active parameter be used
  as an operator at other positions in the induction test?
  [C145](claims/C145.md) through [C147](claims/C147.md)
  allow continuation arguments in switch laws. Test
  whether these arguments can be neutral applications.
  [C148](claims/C148.md) and [C149](claims/C149.md) give
  a context criterion and sufficient erasures.
  [C150](claims/C150.md) allows each guard pᵢ to occur
  also at other calls. Can pᵢ receive several different
  expressions on x? [C151](claims/C151.md) through
  [C153](claims/C153.md) allow this even for arguments
  coinciding on every abstraction. [C154](claims/C154.md)
  and [C155](claims/C155.md) test all surviving first
  arguments at once. [C156](claims/C156.md) allows
  overlapping sequences at each guard. [C157](claims/C157.md)
  and [C158](claims/C158.md) also allow earlier outer
  parameters. Test whether applications of parameters
  can be admitted via a stronger erasure argument.
- [C159](claims/C159.md) through [C161](claims/C161.md)
  show where deciding common normal consequences at
  mixed expansion depths fails. [C162](claims/C162.md)
  and [C163](claims/C163.md) distinguish the actual
  inclusion problems with a fixed premise. [C164](claims/C164.md)
  answers the analogous hardness question for equality
  even at arity one. [C165](claims/C165.md) exhibits
  fixed positives with hard comparisons that require
  solvability for a loss. [C167](claims/C167.md)
  transfers every negative for projected words with
  closed operands and [C171](claims/C171.md) for
  any one projected law on neutral fields.
  [C170](claims/C170.md) and [C172](claims/C172.md)
  decide common consequences at Simple solutions for
  one extra field. [C173](claims/C173.md) through
  [C175](claims/C175.md) handle arbitrary neutral
  fields with a common projection. [C176](claims/C176.md)
  through [C180](claims/C180.md) remove the projection
  in several cases, including one law between neutral
  tuples. [C186](claims/C186.md) covers a single curried
  law at any two lengths. [C190](claims/C190.md)
  and [C196](claims/C196.md) give simultaneous
  results for permuted data. Test the two laws
  of [C197](claims/C197.md), which exclude every
  such finite action on their full triples.
- What is the exact complexity of sufficiency at I? A lower bound there
  needs a fixed target. The first-failure argument of C066 varies X.

These are follow-ups. No external review or submission is implied.

## Existence and reuse

The four steps below cover [Theorems 14–16](../output/pdf/tlca24.pdf#page=44).
See the [review](../reviews/observations.md) for the formal scope.

1. [A022](approaches/A022.md) separates checking a candidate from
   finding whether any solution exists. Treat adaptive queries explicitly.
2. [A023](approaches/A023.md) classifies reuse of one closed term in both equations, starting at two.
3. [A024](approaches/A024.md) tests both semidecision directions for the candidate and probe problems.
4. [A025](approaches/A025.md) consolidates the Lean interfaces, focuses the LaTeX manuscript, rebuilds
   the reading copies and source ZIP, and checks review and replay from clean sources.

[Q007](questions/Q007.md) has a negative answer by [C065](claims/C065.md).
It remains open which negative equations admit finite certificates.

## Four milestones after Q006

The four steps are complete within the scope of the
[paper](../output/pdf/tlca24.pdf). Each builds on the preceding proof.

1. [A018](approaches/A018.md) fixes the observations and the marker list.
2. [A019](approaches/A019.md) fixes one candidate and allows arbitrary bodies.
3. [A020](approaches/A020.md) separates deciding sufficiency at a fixed
   candidate from deciding recoverability with the candidate as input.
4. [A021](approaches/A021.md) gives the raw tests, the
   [independent readings](../reviews/information-boundary.md) and the
   [proof and publication checks](../results/information-boundary.json).

A024 takes up the semidecision question left by these four steps.

## Publication requirement

For this and every subsequent paper revision, keep the editable
[LaTeX](../paper/tlca24.tex), any required local inputs and its matching
[PDF](../output/pdf/tlca24.pdf) together on public `main`. Keep direct
links and the build command in the README. Label work in progress, credit
prior authors and identify the scope of the Lean theorems. Before marking
a revision published, [rebuild from clean source](../docs/reproduction.md#rebuild-the-paper),
inspect the rendered pages, then verify both files and links at the
public commit. [Publication check](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/47).

Use the [publication standard](../AGENTS.md#publication-standard-for-every-manuscript)
for every article, companion and appendix. Keep the
[standalone source package](../output/latex/tlca24-source.zip) current
and test it against the published copies. [Issue 63](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/63)
records the conversion and the public checks.

## Publication checks

[A012](approaches/A012.md) covers the proof simplification and publication
audit. Keep one current paper, with the PDF as the reading copy and
LaTeX as its editable source. Preserve the two earlier papers and their
own proof pins. Follow the repository checks and the [review record](../reviews/README.md)
when revising theorem statements or proof links.

## Review and publication

For [A013](approaches/A013.md), lead with the recovery classification,
the sharp internal eta obstruction and the uniform translator. Explain
the exact probe criterion separately from the existence theorem. Recheck
the primary sources, proof coverage, references and rendered paper.
Obtain independent paper-only and formal readings. Record any dissent,
reproduction evidence and a venue assessment. Human authorship, disclosure
and submission are separate decisions. Keep external review open.

## Variants of the observation

[A014](approaches/A014.md) keeps free parameters fixed under β.
[A015](approaches/A015.md) uses βη at both equations for closed inputs.
[Integration](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/66) covers the joint audit,
the [fixed-parameter fixtures](../experiments/records/E001.md) and
the [βη fixtures](../experiments/records/E002.md). Keep the
[approved problem](problem.md) and the scope of both variants distinct.

## Finite families at the identity

[A016](approaches/A016.md) starts with two probes at arity two.
[C044](claims/C044.md) implements a test for a single bare variable.
[C045](claims/C045.md) combines two such tests at every arity above one.
The [paper](../output/pdf/tlca24.pdf#page=35) gives the construction
and the four possible answer vectors. Preserve both negative controls
when changing the definition of sufficiency.

## Restrict the probes to deeds

[A017](approaches/A017.md) starts with the two projections at arity two.
[C046](claims/C046.md) gives one normal argument list for any finite
list of closed normal markers. [C047](claims/C047.md) transfers the pair
and both collisions to η-free deeds. Preserve the distinction between
a fixed marker list and all normal arguments in future changes to
the [article](../paper/tlca24.tex), PDF, ZIP and verification.

## Current result

[A013](approaches/A013.md) gives necessary and sufficient conditions
for fixed probes. [C040](claims/C040.md) covers arbitrary families.
[Q005](questions/Q005.md) and [Q006](questions/Q006.md) are resolved.
Even a sufficient pair of η-free deeds at I can have no sufficient member.

[A011](approaches/A011.md) constructs a closed lambda term sending each
closed candidate to one exact probe, uniformly over all inputs with
eta-free bodies and the fixed common positive arity and markers.
[C035](claims/C035.md) also proves injectivity on closed beta classes.

[A010](approaches/A010.md) decides inclusion and equality on the clean
fragment using syntax alone. The proof never tests the conversion of
arbitrary closed terms. This compares sets without obtaining any individual membership bit.

[Q002](questions/Q002.md) has a positive answer from [A008](approaches/A008.md). Preserve a finite list of true and false equalities using a single closed assignment. The probe may have to change the first entry. The earlier [C013](claims/C013.md) is consistent with this result. Both Q001 and Q002 use closed inputs of a known common positive arity and beta equality.

The earlier finite construction allows the probe to depend on the bodies. A011 removes that dependence. If the syntax or equality changes, recheck the opening and translation lemmas first.

## Previous routes

[A001](approaches/A001.md) and [A002](approaches/A002.md) establish the recovery criteria and proof-length certificate. [A003](approaches/A003.md) and [A004](approaches/A004.md) classify the unrestricted closed-set question. [A005](approaches/A005.md), [A006](approaches/A006.md) and [A007](approaches/A007.md) sharpen the bounds, generalize the loss and provide the combined review.

## Decision log

| Date | Decision | Evidence | Consequence |
|---|---|---|---|
| 2026-12-13 | Compress the test and remove height bounds, then test optimality. | [A005](approaches/A005.md) | Compare arbitrary original equations with the empty set. |
| 2026-12-13 | Retain all prefix arguments and encode an arbitrary equation via a pair. | [A006](approaches/A006.md) | Test eta-free inputs separately. |
| 2026-12-13 | Separate eta-free normal forms by one tuple of abstractions. | [C012](claims/C012.md) | Check what is left of Q002. |
| 2026-12-13 | Consolidate and review all statements and pin a single checked version. | [A007](approaches/A007.md) | Verify clean reproduction and hosted release. |
| 2026-12-13 | Put both programs in the candidate instead of a controller in the input. | [C013](claims/C013.md) | Separate fixed first-entry failure from Q002. |
| 2026-12-13 | Preserve all comparisons of a finite list by a closed assignment. | [C014](claims/C014.md), [C015](claims/C015.md), [C016](claims/C016.md) | Recover inclusion for eta-free inputs at every positive arity. |
| 2026-12-13 | Count internal eta redexes and vary the two arities. Distinguish decoding from recovery. | [A009](approaches/A009.md) | Check direct Church markers and both sides of the sharp boundary. |
| 2026-12-13 | Establish the zero versus one threshold, classify both length orders and prove the decoding boundary. | [C017](claims/C017.md), [C018](claims/C018.md), [C019](claims/C019.md), [C020](claims/C020.md) | Test whether inclusion is decidable on the clean fragment. |
| 2026-12-13 | Label syntax before beta substitution, then merge equal keys and realize the remaining colours. | [A010](approaches/A010.md) | Verify both directions and termination of the executable test. |
| 2026-12-13 | Prove an executable decision for closed inclusion and equality on clean bodies. | [C023](claims/C023.md) | Test finite probes chosen before seeing the inputs. |
| 2026-12-13 | Fix the candidate and probes before seeing an equation. Allow arbitrary readout. | [A011](approaches/A011.md) | Test the order of quantifiers in the binary case. |
| 2026-12-13 | Pair whole histories with their abstracted values. Use a fixed generator row to remove dependence on the assignment. | [A011](approaches/A011.md), [C035](claims/C035.md) | One injective closed translator suffices. Check presentation and simplify the proof for human review. |
| 2026-12-13 | Share the application lemma, test the converse, and verify the editable paper against the proof. | [A012](approaches/A012.md), [C036](claims/C036.md) | The necessary probe conditions alone fail. See the [reading guide](../reviews/publication.md) for human review. |
| 2026-12-13 | Classify the induced action at I, then characterize arbitrary families by two swaps per coordinate. | [A013](approaches/A013.md), [C040](claims/C040.md), [C041](claims/C041.md) | Separate sufficiency from finding a sufficient member inside a given list in [Q005](questions/Q005.md). |
| 2026-12-13 | Preserve a mark on the bare first or last variable and clear it on a completed application. | [A016](approaches/A016.md), [C044](claims/C044.md), [C045](claims/C045.md) | Disjunction recovers the original bit while each singleton fails. |
| 2026-12-13 | Match all readings of each closed probe by an η-free deed. | [A017](approaches/A017.md), [C046](claims/C046.md), [C047](claims/C047.md) | The negative answer survives. The list of arguments depends on the fixed markers. |
| 2026-12-13 | Preserve all bits with deeds on fixed markers and count the free occurrences in an open test. | [A018](approaches/A018.md), [C049](claims/C049.md) | At equal lengths one free occurrence suffices. Unequal lengths fail. |
| 2026-12-13 | Compare the β-classes left by one fixed candidate and separate the divergent cases. | [A019](approaches/A019.md), [C050](claims/C050.md), [C051](claims/C051.md), [C052](claims/C052.md) | The semantic criterion applies at every common positive arity. |
| 2026-12-13 | Reduce from all closed programs to η-free deeds and diagonalize on syntax codes. | [A020](approaches/A020.md), [C053](claims/C053.md), [C054](claims/C054.md) | The promise still allows undecidability. Distinguish the two inputs to the decision problems. |
| 2026-12-13 | Realize two closed assignments before choosing the equation and check the paper against the raw statements. | [A021](approaches/A021.md), [C055](claims/C055.md) | Keep recursive undecidability, the direct formal diagonal and the paper-only extensions separate. |
| 2026-12-13 | Realize every subset by clean equations and count the possible replies. | [A022](approaches/A022.md), [C056](claims/C056.md), [C057](claims/C057.md) | Distinguish bounded queries, all reply functions and genuine inputs. |
| 2026-12-13 | Compare the same X at two markers. Cancel and close a minimal collision. | [A023](approaches/A023.md), [C058](claims/C058.md) | Reuse is independent of common length above one. |
| 2026-12-13 | Use rigid marks for the positive diagonal and an infinite final argument for the negative diagonal. | [A024](approaches/A024.md), [C060](claims/C060.md) | Recognition of insufficiency splits at separation. |
| 2026-12-13 | State the raw results, inspect the model assumptions and replay both builds. | [A025](approaches/A025.md) | Keep [Q007](questions/Q007.md) separate. |
