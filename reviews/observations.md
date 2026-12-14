# Independent readings of Theorems 14–16

13 December 2026 · [First draft](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/commit/ffa3ae7e170a9f60b49f0a67977a6b5f259c25e3) · [Revised paper](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/commit/5a673dda0baa1373ce7150b063cea3af2346fdba) · [Article](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/blob/5a673dda0baa1373ce7150b063cea3af2346fdba/output/pdf/tlca24.pdf#page=40)

These were independent internal readings by AI agents. There has
been no external peer review. The readings address the proofs and
scope. They do not establish priority.

## Reconstruction from the question and paper

The first reader used [the problem sheet](https://tlca.di.unito.it/opltlca/problem24.pdf),
[the Coda, p. 27](https://www.cs.ru.nl/~henk/CBM.v2.pdf#page=27)
and the manuscript alone. The reader compared the new pages with
the LaTeX and gave the following reconstruction before seeing any
formalization or earlier reviews.

1. Cancellation at the fresh head variable after applying X forces
   X to equal the table, then tests a single entry. A query matches
   one block of rows or none. Two columns with the same vector of
   blocks must disagree on some row. This gives a common left side
   even on the single-class promise. Flattening handles bounded
   trees. A hard prefix extends to a total reply. Realizability of
   this limit is missing, as required by the stated open question.
2. The two comparisons with η-expansions force the second reading
   to be rigid. If X exposed a lambda, the first reading would
   expose one, yielding a head normal form for X and contradicting
   Theorem 12. A return through a normal application gives an
   impossible second comparison. Conversely reflection of normal
   syntax under substitution works at both the original length
   and length one, where known-length injectivity applies.
3. The two candidate diagonals use the identity transformation
   and a function that reads its argument at I. Rigid marks
   preserve the residual comparison for the sufficiency diagonal.
   The gate with an infinite-order final argument separates the
   encoded inputs when the control is rigid. This proves the
   negative direction for insufficiency. When X separates, a
   single distinct pair with a common reduct is a finite witness.

The reader asked whether the complement construction at Z = I
returns λu.Ω. The body still has its last argument. It reduces as
`I (λu.Ω) (h I) → (λu.Ω) (h I) → Ω`, so the full term is
β-equal to λh.Ω. This agrees with the [formal calculation](../formal/FrontierResearch/Semidecision/Diagonal.lean).
The paper now shows both steps. The reader also emphasized that
application decomposition needs rigidity of both operators. Appendix W
now names them explicitly. No theorem or Lean argument changed.

## Formal statements and assumptions

A separate reader checked the source sheet, Barendregt's Coda and
[C056](../research/claims/C056.md) through [C061](../research/claims/C061.md)
against the 15 new modules at [b3f2a25](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/commit/b3f2a25ed37e6bc7b54f14b27ef8d9d4b687b89e)
and the four statements in [Observations](../formal/FrontierResearch/Observations.lean)
at [5c1a8c3](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/commit/5c1a8c373c13e5f6b131061cc10f1ed83555a856). The reader reported no
failed declaration or gap between the stated hypotheses and the proofs.
The review highlighted the following distinctions.

- The common arity in the new results is `n+2`. Closed β-normal
  inputs have scoped neutral bodies. η-freedom may concern a body or
  the entire input. The hard instances use every prefix variable.
  The source sheet permits broader readings.
- The promise of at most one closed β-class concerns the original
  equation. `finite` even allows arbitrary marker terms in the raw
  encoding. `allReplies` uses admissible markers for normalization.
  The proof does not assume the limiting replies are realizable.
- `allLengths` compares different common lengths above one by the
  same rigid, no-return criterion. It does not compare two unequal
  lengths within a single equation.
- The recognition lower bounds use a class of clean bodies containing
  the last variable and its self-application. The probe promise must
  include every clean deed. `identity` covers both restrictions on
  source syntax. The recognizer in Lean returns I on positives and
  has no reduct headed by a lambda on negatives.
- Lean checks the syntax diagonals, finite verifier and formulas.
  The ordinary machine simulation, enumeration, quantifier rearrangement
  and hierarchy upper bounds are on paper. We assert no completeness
  result for that hierarchy.

Appendices V–Y and the [Lean guide](../formal/README.md) distinguish
these scopes. The [replay receipt](../results/observations.json)
records the independent builds and the exact dependencies.

## Remaining question

A separate exploratory attack tried to approximate one fixed negative
equation on arbitrary finite lists. It works for a restricted class of
readings. [Q007](../research/questions/Q007.md) gives two legal probes
that refute the general construction. Neither that failure nor the
limit argument settles termination on genuine equations alone.
