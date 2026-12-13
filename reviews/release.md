# Independent readings for v1.0.0

13 December 2026. [Paper](../output/pdf/tlca24.pdf) · [Proof](../formal/README.md) · [Verification](../results/README.md) · [Open variant](../research/questions/Q002.md)

These are the integrator's reports of independent Codex readers in fresh contexts. They had read-only scopes and did not run builds. This is an internal project review. No external peer review is claimed.

## Mathematical reconstruction

A fresh reader began with the sheet, the Coda and the new paper, without consulting Lean. The first typeset review copy had SHA-256 `20d5b9fddb435884577211e511309986a9ed85e4136a2a9ebb4ba497058e9386`. The [candidate paper](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/blob/eb59f180bd8224559ab68eaa05a68e551405194e/paper/tlca24.tex) adds the divergent example and an expanded Appendix A. This review concerns the following arguments.

- At one argument a constant test suffices. At higher arity a tuple reads the fresh tail variables. Substituting projections from one free variable and reversing by a tuple gives the open criterion. Invariance of the tags and joining two lifted reducts give the one-sided promise. The lower bound must adapt to the fixed probe, including the case where its first entry differs from I.
- With all closed answers, the equality of the two predicates splits according to whether the second slot converts to a lambda. The closed term H is the main dependency. The reader accepted the fixed-test argument, sharpness table and arity distinction, but treated the internal construction of H in Appendices B-E as plausible and asked for formal scrutiny. The separate [witness review](whole-relation.md) examines the induction and [Trace](../formal/FrontierResearch/Trace.lean) and [Plotkin](../formal/FrontierResearch/Plotkin.lean) were replayed in the release check. The short persistence argument on page 3 also gives an independent mathematical route to the needed property.
- The reader accepted the limited scope of the eta-free results. We distinguish the broader sheet from the closed, equal-prefix Coda throughout. The former does not explicitly impose those conditions.

**Corrections.** In [the revised text](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/commit/c05415d056d62d3027436098929d829e731d0c84), page 2 explicitly identifies the open solution with one free occurrence as the unrestricted upper bound. Page 3 forces A equal to the pair and A K equal to I before using the final argument. Without this the compiler could erase that argument. Appendix A measures the two lifted endpoints before tagging. The tagged terms can be taller than k. The certificate chooses i,j, then computes k. There is no fixed bound or decision procedure.

## Source and Lean reader

A fresh reader inspected the [sheet](https://tlca.di.unito.it/opltlca/problem24.pdf), [Coda p. 27](https://www.cs.ru.nl/~henk/CBM.v2.pdf#page=27), and the actual Lean definitions at [86c1d49](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/tree/86c1d494b6f3367176495803314854bf7bc596c5/formal). The reader also checked [Slice at 10705fe](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/blob/10705fe292ecfd203896c37391405224468970a5/formal/FrontierResearch/Slice.lean). The only proof added at the latter revision was Slice.

- The sheet allows arbitrary normal forms and zero initial lambdas. The Coda motivates closed inputs at common arity. The main theorems use the latter scope. Scope and neutral normality in [Normal](../formal/FrontierResearch/Normal.lean) enforce the exact prefix. Markers require closedness, beta normality, the syntactic EtaFree check and pairwise distinctness. [Beta](../formal/FrontierResearch/Beta.lean) includes congruence under binders without eta.
- The reader found no direct quantifier error. [oneFree](../formal/FrontierResearch/Sharp.lean#L63) uses a closed decoder and its reading law. [fixedTests](../formal/FrontierResearch/Fixed.lean#L139) needs the specified normalization promises. [optimal](../formal/FrontierResearch/Optimal.lean#L77) chooses the counterexamples after the probe.
- [equation](../formal/FrontierResearch/Universal.lean#L178) accepts arbitrary unary syntax, including redexes, as data. Its three outputs are the normal inputs to the deed problem. This embedding does not eliminate the closedness and arity conditions on those outputs.
- [separate](../formal/FrontierResearch/Eta.lean#L79) concerns equality of two terms. [failure](../formal/FrontierResearch/Slice.lean#L22) fixes one first entry. The reader rejected any inference of the all-entry statement Q002.

**Objections and response.** The reader withheld release approval on the evidence then visible. Two older receipts covered 111 and 203 entries, the second was still called current, and neither included standalone verification or Slice. Both are now labelled historical. The [new clean receipt](../results/release.json) covers the 271-entry module audit. [Portable evidence](../results/portable.json) covers the separately generated file and paper from the same revision. The scope is explicit at the entry points. We make no claim that Lean formalizes a separate eta calculus.

## Adversarial eta-free attempt

Another reader tried a controller χₐ(b) = λw.a (b w). It reproduces the desired expansion at I. The reader pointed out the second projection case, where the original guard loses its force. The integrator chose a = Ω in this case and obtained the [explicit refutation](../notes/2026-12-13-slice.md). The useful residual example was replaced by a smaller pair inside the candidate and proved in [Slice](../formal/FrontierResearch/Slice.lean). The all-entry variant remains open.
