# Adaptive search and joint sufficiency

[Paper](../output/pdf/tlca24.pdf) · [Source](../paper/tlca24.tex) · [Claim register](../research/INDEX.md) · [First readings](certificates.md)

These were separate internal AI readings. They do not establish
priority and do not count as external peer review.

## Reconstruction from the original and manuscript

A fresh reader worked from the [original question](https://tlca.di.unito.it/opltlca/problem24.pdf),
the [Coda](https://www.cs.ru.nl/~henk/CBM.v2.pdf#page=27) and the
manuscript alone, before seeing any Lean or prior reviews.
[First paper checkpoint](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/commit/7083da1393ce7667df1d8ea8f57622f1a1c481b3) ·
[Revision after review](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/commit/a86ee88d49407f08d824f90b72beeba53b145aa6).

The reader reconstructed the membership problem, the witness separating
closed from open arguments, loss through an internal η-redex and
the translator on clean bodies. They checked the unequal-length
example. For existence they recovered the divisibility construction
and the strategy on the fixed negative. They distinguished the sharp
pair of tests from a procedure working on every hidden equation.
They reconstructed the intended joint reduction and asked for a
separate uniform search argument.

### Objections and responses

- **Choice of a return.** The reader thought the proof required the
  chosen return r to divide a later prime return k. They proposed
  choosing a least period. No such inference is used. If k is a
  return, the query contributed some positive r to the product M.
  Then r divides M, so M is a return. Independently k divides M+1,
  so M+1 is a return. Applying the operation to equality at M gives
  equality at 1 by transitivity. The revised display in §5.1 separates
  the two implications. The unchanged [Lean proof](../formal/FrontierResearch/Certificate/Returns.lean#L77)
  uses precisely these steps.
- **Scope.** The first reconstruction called all probes deeds. A
  closed probe may diverge. Simulation on fixed markers by an η-free
  deed is a separate lemma. The opening now makes this explicit.
  It defines maximal prefix and distinguishes the clean body of
  λa b.a b from the redex at its restored prefix. The abstract
  limits the claim to one interpretation of the koan.
- **Head computation.** Moved the indexed reduction and stack proof
  before the numeral test in Section 5. Substitution of I can expose
  a new redex at head s. The proof treats that case separately and
  decreases the specialized computation length.
- **Two certificates.** The path has five vertices and four edges.
  The revision labels the edges by closed solutions, distinguishes
  persistent free-variable occurrence from the η comparison, and
  states why self-reducing tags reflect equality of the untagged
  normal forms.
- **Complexity.** The revised paper gives a separate uniform search
  claim, the forced Boolean readout and the two computable syntax
  transformations. It spells out the rigidity branch, treatment of
  states in argument position, weakening, and the induction measures
  for comparing states with abstractions. These additions clarify the
  previous proof. No Lean theorem or premise changed.

### Second reading

The same reader checked the revised passages without opening Lean.
They confirmed the separate divisibilities, scope, stack argument,
test construction, search contract and induction measures. They
found no remaining material objection. We retained two phrases after
considering their optional edits. A return at zero is automatic, so
a nonempty return set alone would be too weak. We explicitly say
positive return. Substitution of the neutral normal body R for b does
preserve β-normality before tagging. The subsequent tags themselves
are not normal. The proof uses their stability under reduction.

## Raw definitions and formal reduction

A separate reader used the [original sheet](https://tlca.di.unito.it/opltlca/problem24.pdf)
and the Lean sources at [d2d043b](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/commit/d2d043b9acf1d8c1421627d3cfc36b4f15e7592d).
The reader inspected the hypotheses of [reduce](../formal/FrontierResearch/Hierarchy/Reduction.lean#L19),
[the compiler](../formal/FrontierResearch/Hierarchy/Joint.lean#L17),
the point bound and the recognition bridge. This was a source review.
The integrator separately ran the builds. [The two later qualifications](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/commit/fc9b371feba3b0d355c96eac09f3ac9300aeae6f)
only select the same lemma by namespace in the standalone proof.
The other Lean change there is a reading guide.

The reader confirmed that both output maps have syntax realizers.
They send each input e to a closed candidate and a clean deed. For
each fixed admissible marker family at arity n+2 the joint answer on
each of the three stated classes is equivalent to the universal search
predicate. The same predicate describes recovery from the entire set
at the output candidate on unrestricted inputs. The formal marker
premise admits a supplied decoder as well as the η-free case.
`Point` allows open candidates in its definition. The reduction
produces closed ones. Closedness is a decidable input restriction in
the complexity result. The function f itself is total. The property
asks whether **every search** for a zero of f succeeds.

**Objection about the machine model.** The reader accepted the Lean
schema and requested a conventional universal matrix and explicit index
map before accepting an ordinary completeness claim. The reduction
from each primitive recursive matrix separately already suffices under
computable many-one reductions. To remove any ambiguity the paper and
[C067](../research/claims/C067.md) also give one fixed bounded halting
test, the table numbering, compilation of a parameter and decoding by
enumeration of reductions to normal injective tree codes. This addition
is an ordinary proof by the integrator. We do not report a kernel proof
of Turing simulation, an independent endorsement of the added paragraph
by that reader or a Π⁰₂ upper bound for individual recovery.

## Integration

The [certificate review](certificates.md) preserves the earlier
objections, the distinction between the two domains and the separate
head and cycle contributions. The integrator compared both branches
with public main. Of 19 remote heads, 18 were already in the integration
history. The independent binary implementation at [ce9f693](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/commit/ce9f693b375232e744b23e0a7f56dab3dd4eee2b)
remains linked by [the earlier review](whole-relation.md). It was kept
separate. No branch or worktree was deleted. The [receipt](../results/adaptive.json)
pins both proof and paper revisions. [Issue 83](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/issues/83)
records the integrated main commit and hosted results.
