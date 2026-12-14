# Independent reviews

[Adaptive search and complexity](adaptive.md) covers the current paper
and the independent Lean reading of the totality reduction.
[Certificates and genuine inputs](certificates.md) records the first
objections and how the proofs of the guard, numeral and cycle were
expanded. These are internal AI reviews. Human review is pending.

[Existence, reuse and recognition](observations.md) covers Theorems
14–16. It separates the paper-only reconstruction from the formal
definition review and identifies the remaining adaptive question.

[Information and decision boundaries](information-boundary.md)
covers Theorems 10–13, the raw translator and the two deeds for
rigid and constant cases. It records the Theorem 13 objection and repair.

[Deeds as probes](deed-probes.md) covers Theorem 9, the finite
simulation, its limit and the separate definition and source checks.

[Two probes at the identity](finite-member.md) covers the reading of
Theorem 8 and the separate audit of the two closed probes in Lean.

[Two variants](variants.md) covers the independent mathematical readings
of the fixed-parameter β and closed βη proofs, including which corollaries
are ordinary arguments and which theorem is conditional.

[Typeset manuscripts](typesetting.md) records the editorial review of
all three articles and points to their reproducibility checks. Page
numbers in earlier reviews refer to the editions reviewed there.

[Which probes suffice?](character.md) records the paper-only and formal
readings of C037–C041, the changes to the main proof and the limits of
these internal checks. See the [external review guide](../docs/external-review.md).

[Publication review and reading guide](publication.md) covers the integrated proof, the independent readings and the new negative control. These are internal AI-assisted reviews. Human peer review is pending.

[Uniform probes and embedding](probes.md) covers the successive
mathematical and Lean readings of C024–C035.

[Decision theorem](decision.md) covers the two readings, proof corrections
and verification of C021–C023.

[Sharp boundary, arities and exact decoding](sharp-boundary.md) records the separate mathematical and formal readings for A009.

[Eta-free inputs, version 1.1.0](eta-free.md) covers C014-C016, the proof of Q002 and the two boundary examples.

[Release 1.0.0](release.md) covers C008-C013 and the combined review. It records the objections and how they were addressed.

The [whole-set review](whole-relation.md) covers C005-C007 and Q001. The account below belongs to the earlier recovery criteria.

## First paper, 13 December 2026

Two new Codex readers worked in separate contexts without the author's conversation. Neither wrote files or ran builds. This is the integrator's account of their findings, separate from external peer review. No conference or journal review is claimed.

## Mathematical reader

The reader started with [the sheet](https://tlca.di.unito.it/opltlca/problem24.pdf) and [the Coda](https://www.cs.ru.nl/~henk/CBM.v2.pdf#page=27), then reconstructed [the four-page argument at 518b9ec](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/blob/518b9ec/paper/deeds.tex) without consulting Lean.

- For C001, lookup returns X and the independent tail variables. Reabstract the two bodies or apply to fresh variables. The empty tail works. The decoder theorem must use closed projection targets.
- For C003 and C004, a common join survives every substitution. Conversely the tags are applications that cannot change in a parallel step. Lift the runs before comparing the endpoints. Their bounded heights exclude accidental matches with the long tower. The small-tag collision is real. It does not prove optimality of the threshold.
- The reader checked both directions of the witness reuse counterexample, the fixed-first-value Plotkin reduction and C002's two different prefixes yielding the same deed. The reader accepted the exact result as partial and objected to any global solution claim.

### Responses

The reader requested a precise source for beta agreement in Plotkin's example. The author checked Hindley and Seldin, Remark 7.3 on pp. 77-78 and Theorem 7.4. [Revision ccbfe48](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/commit/ccbfe48c679667782b0d8a371a9a27e67ed4df6c) states the exact positive and negative strengths. This citation clarification and two wording changes leave the theorem unchanged. The integrator rechecked the diff, rendered pages and links.

The reader flagged zero and unequal arities. Section 4 treats both. The reader's final formulation of the remaining question included unequal arities. The integrator narrows this to Q001 because C002 already rules out recovery in general when arities are withheld. There is no claim that the source requires this particular interpretation.

## Source and formal reader

The second reader compared the sheet and the Coda with the [formal tree at cde8b27](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/tree/cde8b2776b641c4f3be86b4c99d736b962d37470/formal). The reader accepted the restricted conditional theorem. They identified no defect in normalization, injectivity, generic recovery, closed tests, uniform reflection or the certificate equivalence. They confirmed that Conv is beta only and includes reductions under lambdas. They did not independently reproduce the build.

The reader raised five scope points.

1. Input n requires a scoped neutral body. A common positive prefix models the Coda reading. The more general sheet motivates separate counterexamples.
2. The table itself can be open. The last two equivalences quantify closed instances with proof depths. They do not imply Q001.
3. General markers must come with a decoder in Lean. Identity on the selector family proves that the hypotheses are inhabited at every positive arity.
4. The syntax check for eta normality is direct. There is no separate equivalence theorem with an independent eta reduction relation. The integrator added the correspondence below. The fixed-arity parsing proof never needs the eta field.
5. The certificate is existential. Neither join counts nor a terminating search for them are provided.

### Why the syntax tests express the stated restrictions

At an application node, a beta redex has a lambda on the left. Normal recursively forbids that case. Head excludes only a leading lambda. For a normal body that leaves a variable or an application headed by a variable. Closedness under the given prefix forces that head to be a prefix variable.

At a lambda node in de Bruijn syntax, an eta redex has body `ap u (v 0)` with the newest variable absent from u. Such a u is exactly `ren Nat.succ f` for some f. Forward, lower each free index of u by one at its local depth. Absence of the newest variable means no index at the cutoff is encountered. Under a lambda increase the cutoff. This inverts the shift by structural induction. Conversely lifting the shift under binders leaves their own indices intact and skips the cutoff. EtaFree excludes precisely that shape recursively. These observations concern syntax only. No equality proof silently contracts eta redexes.

## Integration checks

The integrator ran the [clean check](../results/verification.json), compared every formal source, audit, test and script hash, and verified that the inventory covers all 111 named theorems. The final PDF has four pages. The integrator rendered all pages using Poppler and checked its 23 declaration links against the named lines at the pinned commit. The earlier TeX edit that broke an item boundary was corrected before committing. No failed build is counted as a pass.
