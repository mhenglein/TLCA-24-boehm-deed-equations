# Independent readings of the information and decision boundaries

13 December 2026 · [Proof](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/commit/cba14310bb0332a2fd3d3170bd05ae5618bf9477) · [First reading](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/commit/032feb36c09b852a73381414ab34732d9870caee) · [Revised argument](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/commit/014e914cff8abde8d3491d0c10e3ad91e86747cd) · [Reading copy](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/commit/d95702937d500b32a7b1116251b3c9c409cb9a2c) · [Evidence](../results/information-boundary.json)

These were read-only internal AI reviews. The mathematical reader
started from the [problem sheet](https://tlca.di.unito.it/opltlca/problem24.pdf)
and the manuscript without using the formal proof. A separate reader
checked the formal definitions, hypotheses and proof dependencies.
Neither review establishes priority or replaces external peer review.

## First reading and corrections

The first reading found an ambiguity that could make Theorem 13 false.
A subclass of *equations* could contain only a single false comparison.
In that case every probe suffices by a constant false readout, although
the comparison fails. Publication was held for clarification.

- **Theorem 10.** A single finite list resets every marker on both
  sides. The guard delays any closed program. Placing the free argument
  between the identity and the final bound argument leaves exactly one
  free occurrence. The article now defines the observation set for
  open tests separately. Candidates remain closed.
- **Theorem 11.** The article now specifies the graph vertices and
  permits two transpositions independently at every closed assignment.
  The second swap fixes the first target because the two equality bits
  match. The induced map on residual classes may depend on the graph
  and the candidate. There is no effectiveness requirement.
- **Theorem 12.** The short description of the residual argument left
  its induction unclear. The revision gives the grammar, the stronger
  assertion for neutral sources, the binder step and both possibilities
  for a constant at zero remaining arguments. For the infinite-order
  counterexample the new rules for carrying an argument give uniqueness,
  stability under substitution and preservation by parallel reduction.
  A common reduct then detects the original argument up to conversion.
- **Theorem 13.** The main statement quantifies over every pair of
  terms from one fixed class, including reflexive pairs. One false
  comparison now witnesses nonconstancy. The arbitrary collection of
  equations has a separate paper-only conclusion allowing either
  constant bit. The promise includes all η-free deeds. The proof
  reduces the unrestricted problem to that promise by the fixed
  structural compiler before applying the supposed decision procedure.

The paper-only reader rechecked the corrected argument at
[014e914](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/commit/014e914cff8abde8d3491d0c10e3ad91e86747cd) and reported no blocking objection.
The final copy also adopts all three minor suggestions. It spells out
the closed β-normal domain of Theorem 12, explains why the operator
of a normal application is neutral, and names the formal diagonal
on syntax codes in the abstract. These edits leave the proof unchanged.

## Earlier checks of the constructions

The observation review checked the prefix reversal, the fixed markers
and the difference between the exact test syntax and the larger
negative class. An η-free deed remains closed. The extension with a
free occurrence is an open test. A deed chosen before the markers
already fails to simulate a particular unary bit.

The candidate review asked for two explicit deeds in place of the
two assignments, and for the infinite-order examples to carry explicit
proofs that they lack head normal forms. Both are now in
[Reading](../formal/FrontierResearch/Reading.lean).
The positive pair uses conjunction and has no minimality claim.
It serves a different purpose from the earlier pair at the identity
that uses disjunction on clean inputs.

## Formal reading

The separate formal reader found no blocking proof defect in
C048–C055. This was a static review. The [kernel checks](../results/information-boundary.json)
were run independently by the integrator.

- [Inputs and markers](../formal/FrontierResearch/Normal.lean#L13)
  require a neutral normal body within the prefix. There is no closed
  input at zero. A free name survives encoding, so its code lies outside
  the closed deeds. The reviewer flagged the broader open-input question.
  The [fixed-parameter variant](../research/claims/C042.md) already
  treats length zero and open inputs under its own conventions. The
  new closed theorem makes no assertion for other readings.
- [The boundary](../formal/FrontierResearch/Information.lean#L158)
  uses actual positive lengths and reverses each shared marker prefix.
  The markers must be distinct closed normal forms with η-freedom
  or an explicit decoder. The same deed works across both lists.
  [OneFree](../formal/FrontierResearch/Information.lean#L16)
  gives a sufficient shape. No open term distinguishes the unequal-length
  examples. The two implications thus cover the whole class of
  one-occurrence tests specified on paper.
- The maps in [the criterion](../formal/FrontierResearch/Candidates.lean#L60)
  need only preserve parallel steps up to conversion. Choosing labels
  uses classical choice. This is a semantic condition. We added the
  requested links from [C051](../research/claims/C051.md) through
  `Candidate.rows` and `Diagram.codes` to distinguish tuple equality,
  normalized observations and the raw equation.
- The head-form obstruction permits arbitrary arguments. The reviewer
  checked the finite and infinite orders, absence of a head form and
  the order of the quantifiers in [twoDeeds](../formal/FrontierResearch/Reading.lean#L37).
  Those deeds are chosen before both inputs.
- In [the diagonal](../formal/FrontierResearch/Diagonal.lean#L67)
  the wrapper sends every closed term into the promise, regardless
  of normalization. The decision program has no obligation outside
  that promise. For the separate candidate problem the loop and the
  identity give opposite controls. The formal result excludes a closed
  λ-program on the specified Scott codes. The ordinary argument for
  recursive undecidability uses [Scott's theorem](../sources/README.md)
  and the effective compiler. Lean does not assume or prove an
  equivalence between the two models.
