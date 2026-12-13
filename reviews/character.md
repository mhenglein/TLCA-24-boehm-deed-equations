# Internal review of the probe characterization

13 December 2026 · [Integration](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/52) ·
[Sources](../sources/README.md) · [Verification](../results/README.md)

Two fresh AI readers worked independently in read-only sessions.
This is the integrator's account. No outside referee or journal has
assessed this manuscript as part of the project.

## What the reviewer should try to break

Fix the candidate and all probes before seeing any equation. Terms may
diverge. Read each probe as a single bit. In the two-slot case at I the
original row is (I,y). A rule accepting the diagonal must take true to
true. The comparison of y with y y forces any sufficient singleton to
take false to false. Replacing a final y by a(a y) therefore preserves
both readings. The identity action must work on all terms on y.

Two further controls test the generalization. The syntax probe in
[C041](../research/claims/C041.md) recovers individual original values
but loses their equality bit. A second example has unequal entries A,B
with A B =β B and fails A A =β A. An exploratory reader supplied the
second construction. The checked proof uses A =β B to infer absorption
on **all** arguments. An equation only at I would not justify that step.

## Reading the ordinary proof

[Issue 59](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/59) used the
[original question](https://tlca.di.unito.it/opltlca/problem24.pdf),
the [Coda](https://www.cs.ru.nl/~henk/CBM.v2.pdf#page=27) and
[the first draft](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/blob/61c262747773a9dce5c398c4b5b8225bc37a7861/paper/tlca24.tex).
The reader did not open Lean or earlier reviews. They could reconstruct
the broad argument and found no counterexample. They advised against
circulating the first draft. In particular, knowing that each equation
has a suitable test does not give a single translator for all equations.

We revised the following points in the [expanded paper](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/blob/cf84beadcec861db8554e2bda4548a019c9066ba/output/pdf/tlca24.pdf).

- Pages 1–3 now fix the ordered lengths, common markers and decoder
  requirement and spell out the implication between sets.
- Page 6 gives the joint tag, rigid cancellation and delayed root
  arguments. Page 14 constructs a classifier instead of assuming one.
- Pages 18–19 separate the fixed finite row from the passage to every
  assignment. Pages 22–23 explain why internal reductions before a
  dispatch do not create spurious equalities. Page 26 checks the
  recursive calls, including the two successive tests.
- Pages 28–30 specify the scope of the right action, prove the flags
  implement the last-binder condition, and give both cases of alignment
  by swaps. We corrected a duplicate theorem number and clarified that
  Lean links cite an earlier commit with the identical formal sources.

On rereading [cf84bea](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/commit/cf84beadcec861db8554e2bda4548a019c9066ba)
the reader judged the manuscript ready for external mathematical
review. They continued to regard the proof of the translator as dense.
They asked for a full call case, a measure for the two folds, the
conversion lemma for a presenter, explicit closure of the abstracted
payloads and clearer wording about the prefix and alignment.

The [proof edit](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/commit/32a963444aa6b7a759fc6c8bb8b194f1fcc5e096)
shows the five application inversions for F and cancellation of the two
sample weights. It gives the lexicographic induction for program laws,
states presentation stability and spells out which side of each equation
is compared. It also clarifies both prefix lengths and the scope of
abstraction. No formal file or theorem changed in these revisions. The
reader checked that change separately and found no substantive regression.
They asked us to keep the uniform translator under the clean-body
condition even in the abstract. The [reading copy](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/blob/2b543bf9c977efa649db36cf5b5dff0a312918f2/output/pdf/tlca24.pdf)
now puts the condition and conclusion in one sentence.

## Definitions and dependencies

[Issue 58](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/58) used
[01489fc](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/commit/01489fcff28e0498504b249b218a08f0d5cc3cc8), the original sheet
and the Coda. The reader inspected Normal, Rows, OneEta, Universal,
Translator and the six probe modules. They found no error of direction
or circular dependency. The observation lemma reduces codes directly.
The diagonal test has an independent false example. The representative
argument forces the action. The generated states and two-swap lemma
supply the family result without assuming a readout. The syntax probe
uses the earlier uniform row theorem.

The reader requested clearer quantifiers. We checked the points against
the source and made these distinctions explicit in Appendices Q–T and
the claims.

- [Markers](../formal/FrontierResearch/Normal.lean#L21) packages closed,
  normal, distinct entries with either eta freedom or a supplied decoder.
  At unequal lengths [the classification](../formal/FrontierResearch/Classification.lean#L66)
  needs only the left premise. Our paper assumes admissibility of both
  lists so the normalization theorem applies on each side. Separation
  itself is unnecessary for the elementary prefix contraction.
- [slots](../formal/FrontierResearch/Classification.lean#L10) reverses
  source order for de Bruijn indices. Index zero is the last slot.
  [SingleExpansion](../formal/FrontierResearch/OneEta.lean#L64) counts
  the three bodies and their wrappers only. The identity boundary lemma
  concerns singletons. General families keep the two filters separate.
- The ordered classification concerns closed tests and candidates.
  The new criteria also apply to open probes. The last two permit open
  candidates with the usual freshening of the tail. This broadens the
  common-arity closed formulation in the Coda.
- The individual-value result concerns beta classes. The labels and
  extensions are mathematical choices. The existence proofs give no
  algorithm for testing arbitrary certificates.

The formal reader did not run a build. The integrator independently ran
the clean checks linked above.

The same reader rechecked [cf84bea](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/commit/cf84beadcec861db8554e2bda4548a019c9066ba)
against these definitions and found no substantive mismatch. They
asked us to emphasize admissibility at both lengths, distinguish the
prose from the checked statements, and retain matching proof links.
The proof edit states the assumptions again on page 1 and describes
the scope of the links in Appendix T. The formal pin is unchanged.

## Separate exploratory question

A suggested proof that two rows merging different tail variables work
jointly only established injectivity of the paired variable codes.
It did not synchronize distinct conversion paths for divergent terms.
The family theorem uses independent permutations and does not rely on
that argument. [Q005](../research/questions/Q005.md) records the
outstanding question. Neither an affirmative nor a negative answer
to Q005 has been released.

## Scope of the checks

The formal and standalone checks both replay Lean's kernel. They cannot
establish priority or exhaust all readings of Böhm's problem. See the
[guide for external review](../docs/external-review.md) for the remaining
human assessment and author decisions.

## Readiness

The working paper is ready for external mathematical review. We have
no unresolved internal objection to C037–C041. The detailed construction
in K–O deserves expert scrutiny. A journal submission needs an author
decision, final credit and disclosure checks and the venue-specific work
listed in the guide. No human review is claimed.
