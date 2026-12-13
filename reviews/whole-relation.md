# Review of the whole closed solution set theorem

13 December 2026 · [Issue 11](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/11) · [Paper](../output/pdf/whole-relation.pdf) · [Evidence](../results/whole-relation.json)

The integrator records the findings of read-only Codex reviewers in separate contexts. Reviewers did not edit the work or run the author's build. This is an internal check, with no external peer review claimed.

## Reconstruction from the original and paper

The mathematical reader read the [problem sheet](https://tlca.di.unito.it/opltlca/problem24.pdf), [Coda](https://www.cs.ru.nl/~henk/CBM.v2.pdf#page=27) and [first four pages at ee492d1](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/blob/ee492d14d8f1b8c7e10097ea6a2813df886ad36f/paper/whole-relation.tex). They did not open Lean. They recovered the positive one-slot result and the negative result for every larger fixed arity. They found no counterexample involving arbitrary finite beta reductions. They objected to calling the original account a fully reproducible proof on paper. In particular the implementation of the stream, simultaneous fixed point and invariant for unrestricted reductions were too compressed. They also opposed any assertion that the broader koan was thereby settled.

**Response.** [Revision f21e28c](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/commit/f21e28c017d2105208c07109cdea2e0e98b5f7a9) retains the four-page argument and supplies two appendices. Appendix A gives closed expressions for the initial state, step and output, calculates both queue transitions and proves coverage on arbitrary stacks. Appendix B spells out the pair of recursive definitions without a fixed point assumption, the sample calculation and the induction through every call stage. It treats reduction under binders, contraction inside arguments and the independent right-side invariant. The scope sentence remains explicit. No Lean source changed.

**Reassessment.** The same reader reviewed the appendix revision without Lean. They checked the cell selectors, both queue transitions, fairness, induction on basis trees and bracket abstraction. In particular, a short stack can give an unintended stack tail, but the outer queue lists remain proper. The reader derived the simultaneous equations by unfolding the pair, checked the transition table and followed preservation through internal reductions, extra arguments, the four independent positions in stage 3 and the protected blocks on the right. They confirmed that the appendices resolved their objection and found the revised proof reproducible on paper. They still found the preservation argument dense.

## Formal statement and dependencies

A fresh formal reader examined the problem, Coda and [proof tree at a54a69e](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/tree/a54a69e6c98a06e9f63e63c650e50d146048124f/formal), read only, without building. They accepted the precise formalization.

- [Input](../formal/FrontierResearch/Normal.lean#L13) gives a scoped, normal, non-lambda body. Wrapping produces exactly the chosen prefix. [Enc](../formal/FrontierResearch/Rows.lean#L165) compares applications of the actual codes. [Determines](../formal/FrontierResearch/Rows.lean#L211) has four arbitrary input bodies, a common m and c, equality for every closed S and the conclusion for every closed X.
- [Beta](../formal/FrontierResearch/Beta.lean#L131) relates the join definition to the beta congruence, including abstraction. [oneSlot](../formal/FrontierResearch/Rows.lean#L216) recovers X with the constant function returning X. The negative statement quantifies the bodies before the marker list. The reader followed the two original sets and the all-closed agreement through [Rows](../formal/FrontierResearch/Rows.lean#L116).
- The reader checked coverage via [Programs.enumeration](../formal/FrontierResearch/Queue.lean#L139), the conditional stream argument in [Plotkin.witness](../formal/FrontierResearch/Plotkin.lean#L149), and the open inequality via [Trace.separate](../formal/FrontierResearch/Trace.lean#L382). The classification has no unproved Plotkin premise.

### Objections and responses

1. **Scope.** The result concerns positive common arity and closed normal inputs. Open inputs, zero and unequal arities are separate. The paper states the restrictions on p. 1. See [C002](../research/claims/C002.md) for boundary cases. The result does not exhaust the koan.
2. **Markers.** Determines is a predicate parameterized by an environment. The final theorem explicitly assumes admissibility. The [formal guide](../formal/README.md) now explains closed, beta normal, eta free and pairwise distinct modulo alpha. The [earlier review](README.md) describes why the syntactic shift test detects eta redexes. Agreement of the raw codes needs only closed entries. For actual deeds use [normalize](../formal/FrontierResearch/Normal.lean#L105) and congruence.
3. **Evidence.** At the proof commit the first receipt, README, state, question record and original paper still described the earlier frontier. The reader correctly declined to count the old audit as evidence. The follow-up includes a [separate receipt](../results/whole-relation.json) for the reviewed commit. The original paper now points to the follow-up. The ledgers and entry points have been updated. Earlier results and their evidence retain their provenance.

## Binary cross-check

A separate Codex Research contribution on [issue 4](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/4#issuecomment-7663457292) provided [a standalone source](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/blob/ce9f693b375232e744b23e0a7f56dab3dd4eee2b/standalone/A003Guard.lean#L653-L664). The integrator read back BinarySeparation, originalRows and the closing theorem and verified the supplied SHA-256, `c00f2e8bde3b1d0cf0ce2f504b3147746cea81b6aee570fc6d9eec4063fe23e7`. That implementation checks normalized deeds and arbitrary, even open, original X at arity two. It shares the base library and the enumeration and witness modules with this work. Its author reports a separate Lean replay. We link the pinned artifact to avoid duplicating the library. It is outside the central 203-declaration audit. The [source notes](../sources/README.md) credit its alternate persistence argument.

## Integrator checks

The [clean replay](../results/README.md) covered every named theorem at a54a69e. All 35 files under the formal, script, test and workflow directories other than the formal README matched the receipt at handoff. All 111 previous axiom sets were unchanged. Both PDFs were rendered, read back and checked against their respective proof commits, 23 declaration links in the earlier paper and 32 in the follow-up. The scripts check local links separately. No experimental or finite-search inference is involved.
