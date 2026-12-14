# Review of the rule on normal contexts

14 December 2026 · [Issue 84](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/84) · local base `6ddb6f905374ef3c00b55adcbcfac6c50ccadd65`

An independent AI reader reviewed the source and both ordinary
claims. The integrator ran the checks. Human review remains open.

| Module | Reviewed SHA-256 |
|---|---|
| [PointTerminal](../formal/FrontierResearch/Hierarchy/PointTerminal.lean) | `3b3e5d9338ea6899e2e9a4d71bad04caea618052e891e1debd579fbd94943783` |
| [PointTemplate](../formal/FrontierResearch/Hierarchy/PointTemplate.lean) | `6ce78fa97a876e7507c5ee9cd562126562c0afa6dfb930584959f7f2f50762a0` |
| [PointSeparate](../formal/FrontierResearch/Hierarchy/PointSeparate.lean) | `ca42a45e3f57e764733fbd119283391746ec7ed2af89589b1d7e49e3843f9643` |
| [PointContexts](../formal/FrontierResearch/Hierarchy/PointContexts.lean) | `91908bfc386158104c2d6ee2d2a3181791f5fcc9231356ae555917578b548610` |
| [PointCriterion](../formal/FrontierResearch/Hierarchy/PointCriterion.lean) | `54ebeb84eaedce79960a30f2562c234a07b66c1cf89d0d5c0ad2e26b17efe001` |

## Applicability of the necessary rule

For [C080](../research/claims/C080.md), the reader checked the
difference between semantics and syntax. The semantic terms may
contain redexes. The marked representatives supplied to the actual
equations are normal. The h slot is syntactically tested under
binders. The guarded substitution avoids capture on both sides,
including in an arbitrary semantic term. The proof shifts h and
the other reference above z. It uses η-expansion of actual
abstractions only where β-conversion validates it.

The general alteration lemma retains the previous specialization
for [C079](../research/claims/C079.md). Either interpolated side
gives the required normal observable after binding the two fresh
names. The four bodies are fixed before testing the probe. The
reader checked the actual last and first marker readings, both
cases of the last reading, the free tail at the candidate, and the
transfer of the binary result through C072.

Two independent approaches suggested that the restriction to
passive k already covers the larger certificate class. The reader
checked the resulting equivalence, including closedness of X and
the strict difference of the independent references u I and w.

## Hierarchy and controls

For [C081](../research/claims/C081.md) the verifier takes only
finite syntax, two certificates, their scripts and a challenge
in the universal block. The reply supplies matching joins. The
lower bound uses the same map on all inputs, including a failure
at zero and success of every search. The interpretation of that
map as computable and the hierarchy completeness statement use
C067. Both controls on admissibility and the strict separation at
I were read back. The full converse remains [open](../research/questions/Q008.md).

With Lean 4.33.1 the modular check passed with 1,712 audited
declarations across 157 modules. All 1,657 previous entries retained
their axiom dependencies. The standalone check also passed. Both
checks used fresh kernel replay.
