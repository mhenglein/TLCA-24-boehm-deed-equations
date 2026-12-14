# External review and possible publication

13 December 2026 · [Manuscript](../output/pdf/tlca24.pdf) · [Source](../paper/tlca24.tex) · [Checks](reproduction.md)

## Scope for a referee

Please assess the classification for closed beta-normal inputs at fixed
ordered arities, and the exact tests at a common positive arity. The
original problem invites several readings. The contribution here concerns
information in solution sets. No claim of priority or definitive resolution
of the koan is made.

Seven proof questions deserve particular attention.

1. In Sections 2–4, do the changes of quantifiers and the single internal
   eta redex give exactly the advertised loss? Compare the independent
   construction of the witness in Appendices B–E with the shorter literature
   argument in Section 3.
2. Does the construction in Appendices K–O justify one translator even on
   diverging arguments? In particular, check the passage from restricted
   reductions to arbitrary reductions, the use of weights for reflection
   and the final change from one row to every assignment.
3. In Appendices Q–S, do the three flags admit exactly the desired bodies?
   Does the second decoder law account for all Boolean readouts?
   In [Theorem 8](../output/pdf/tlca24.pdf#page=35), does the extra mark
   survive opening a state at a fresh local while disappearing at each
   sampled application? This distinction is essential for the two
   probes. In [Theorem 9](../output/pdf/tlca24.pdf#page=37), check that
   the same argument list works for every program at the fixed markers.
   Verify that the probe itself stays in βη-normal form even when its
   readings diverge.
4. In [Appendices T and U](../output/pdf/tlca24.pdf#page=39), check the
   change from ordered arities to a single candidate, lifting through
   the two tags, and preservation of a stored argument under parallel
   reduction. Does the diagonal always ask the decision program about
   a promised input? The paper uses Scott's theorem for recursive
   undecidability. Lean separately rules out a closed decision program
   on the specified syntax codes.

5. In [Appendices V–X](../output/pdf/tlca24.pdf#page=44), check the
   two uses of finiteness, the distinct termination promises and the
   two marker readings in the proof about reusing X. For recognition,
   check reflection under marking, compilation with one fixed operator
   and the transfer from the λ-program model to ordinary semidecision.

6. In Section 5, check the fixed left side, closure of the guarded
   class under substitution, the head calculation after specializing
   the variable to I and the period count under strong reduction.
   Does the prime argument work on the actual negative run? Contrast
   the full domain in Appendix V with the zero-or-one-class promise.
7. In Theorem 17, verify the represented maps to both syntax trees,
   the argument comparing a state with an abstraction and the first
   failed stage. The universal machine coding is on paper. The Lean
   result starts with a primitive recursive test. The lower bound varies
   both inputs and leaves open the exact complexity at I.

## Venue recommendation

[Logical Methods in Computer Science](https://lmcs.episciences.org/page/list-of-topics)
lists functional programming and lambda calculus. It is a good subject
fit for the proofs and their Lean verification. Barendregt's
[account of the problem](https://www.cs.ru.nl/~henk/HB.Boehm.pdf#page=25)
appeared there. First seek specialist review of the mathematics and
attribution. Internal AI readings do not provide external peer review.

The [editorial policy](https://lmcs.episciences.org/page/policies)
sets a high bar for papers claiming long-standing problem solutions.
If that policy applies, it calls for a cover letter explaining the new
ideas and expects prior public expert discussion. The
[author instructions](https://lmcs.episciences.org/page/authors-information)
and [checklist](https://lmcs.episciences.org/page/authors-submit)
require a public CoRR/arXiv preprint with TeX sources and the cs.LO
category before submission. A venue version should use the
[journal style](https://lmcs.episciences.org/page/authors-latex-style).
The present file uses the repository's article layout.

## Decisions before submission

- Confirm the responsible human authors, order, affiliations, contributions,
  acknowledgments and permission to use all author details. Software
  citation metadata alone cannot establish a manuscript byline.
- Have those authors check the mathematical claims and
  [attribution](../sources/README.md). Preserve the disclosure of AI use
  in research, Lean development, drafting and internal review. Check the
  selected venue's current requirements before finalizing it.
- Decide whether to pursue anonymous review. The public proof links and
  repository history identify the project. The current copy is unsuitable
  for blind review without further preparation.
- Decide separately on any outreach, public discussion, preprint,
  licensing, venue, handling editor and submission. No outside reviewers
  have been contacted or submissions made as part of this preparation.
