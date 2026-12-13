# Reading the proof of the recovery boundary

13 December 2026 · [A012](../research/approaches/A012.md) ·
[Reviewed paper](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/blob/af0eb4bbb5ee400b3814dbbcf19a7bf14964bc8d/output/pdf/tlca24.pdf) · [LaTeX](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/blob/af0eb4bbb5ee400b3814dbbcf19a7bf14964bc8d/paper/tlca24.tex)

## For a human reader

Start with [Böhm's question](https://tlca.di.unito.it/opltlca/problem24.pdf)
and the [Coda, p. 27](https://www.cs.ru.nl/~henk/CBM.v2.pdf#page=27).
Pages 1–4 give the argument. To challenge it, check these distinctions.

1. **What is observed?** Equality of the two encoded solution sets compares
   two equations, hence four inputs. It gives one bit per closed probe.
   Seeing the encoded terms is stronger. Compare the decoder and trailing
   binder example on [page 14](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/blob/af0eb4bbb5ee400b3814dbbcf19a7bf14964bc8d/output/pdf/tlca24.pdf#page=14).
2. **Which inputs?** Keeping every binder but permitting a single internal
   eta redex already allows one equation to hide all the packed solutions
   of any submitted unary equation. The positive case strips all initial
   lambdas before checking for eta redexes. At different arities even
   entirely eta-free projections can collide.
3. **Where does the uniformity enter?** On [page 16](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/blob/af0eb4bbb5ee400b3814dbbcf19a7bf14964bc8d/output/pdf/tlca24.pdf#page=16)
   the row of combinators and free variables is fixed. The list enumerates
   clean operations. Inputs to the embedding may diverge. Check the
   assignments of labels on page 19 before using the projection argument.
   The program on pages 20–22 computes syntax without testing beta equality.
4. **Could a simple test suffice?** At I, finite sufficient families
   must change the first entry and achieve an infinite-order,
   nonabsorbing second reading in the same test. Even these three
   properties together fail to suffice. Compare both projections on
   [page 23](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/blob/af0eb4bbb5ee400b3814dbbcf19a7bf14964bc8d/output/pdf/tlca24.pdf#page=23) and check the two
   cancellations with the head rigid.
5. **What is decidable?** [Page 15](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/blob/af0eb4bbb5ee400b3814dbbcf19a7bf14964bc8d/output/pdf/tlca24.pdf#page=15)
   takes four bodies as input. The proof of completeness constructs a
   countermodel when the finite closure leaves two labels distinct.
   No algorithm for testing a given divergent candidate is assumed.

## Formal changes

The [proof revision](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/commit/5eb220b32038f0e8fe21528677e34846fc270619)
factors the two application inductions through
[feedFree](../formal/FrontierResearch/Gate.lean#L39). The final contraction
is narrow if the substituted lambda stays simple or if the last argument
is simple. The sender and projection uses satisfy opposite sides of this
disjunction. The specialized internal lemma Program.spend is retired.
[Control](../formal/FrontierResearch/Control.lean) adds the converse
counterexample. Eight aggregate imports reach the entire 66-module
inventory, counting the aggregate. The exact axiom sets of all 818
retained declarations match the preceding audit.

## Branch evidence

The [binary alternate proof](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/blob/ce9f693b375232e744b23e0a7f56dab3dd4eee2b/standalone/A003Guard.lean#L653-L664)
remains a separate check. The alternate persistence argument inserts
Ω in front of an argument so its outer applications never consume it.
This protects the position of a free occurrence in the conditional
argument. The final standalone proof also gives a direct stream construction.
The [earlier review](whole-relation.md) records the limits of independence.
The source checksum still matches. It is outside this project's axiom count.

Two local contributions were compared with the integrated proof.
The syntax enumerator has exactly the same source as
[Enumerate](../formal/FrontierResearch/Enumerate.lean). Its
[revised note](../notes/2026-12-13-enumerate.md) clarifies the induction
and gives a portable check. In a separate unfinished draft, a realizer
computes an output code by a path of cost zero. Pair selectors and a
continuation make administration free. These ideas are present in
[Recursors](../formal/FrontierResearch/Recursors.lean) and
[Computable](../formal/FrontierResearch/Computable.lean).
The local draft alone does not establish recursion and dispatch. See
[C027](../research/claims/C027.md) and [C030](../research/claims/C030.md)
for the checked contracts. Neither local contribution needs to be
overwritten to reproduce the proof.

## Independent source and Lean reading

A separate Codex reader read both primary sources before opening the
[formal tree](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/tree/5eb220b32038f0e8fe21528677e34846fc270619/formal).
They read the source without consulting earlier reviews or build output.
They found no specification mismatch in the declarations they checked.

* The marker hypotheses admit the ordinary selectors. In Classification
  the parameters count the remaining binders after the first. Zero in
  that convention means unary. A closed neutral input with no initial
  lambda is impossible. Substitution in the residual keeps the last
  variable fresh. Wrapping and reversing slots agree with source order.
* The selected second reading exists by the implemented dispatcher and
  singleton theorem. Two binders already separate it from I. The constant
  table fails for the first and last projections. This refutes the proposed
  sufficiency of the three conditions at I, even allowing the readout to
  reverse the bit. It says nothing against the existence of a good test.
* A path of cost zero can take many narrow steps. The final argument I
  allows the four-way projection. In de Bruijn order the slots are
  I, f, g, w. The program invokes only the last three selectors.
* [includes_iff](../formal/FrontierResearch/Decision.lean#L70) and
  [equivalent_iff](../formal/FrontierResearch/Decision.lean#L76) use
  arbitrary admissible markers. The corollary for original inclusion
  instantiates selectors because its premise is a Boolean statement
  about syntax alone.

## Independent paper reading

A fresh Codex reader reconstructed the argument from the source sheet,
the Coda and the [paper](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/blob/968f0f020d418d8bf5b3d5bc3e9db87c1ab0c86c/paper/tlca24.tex)
alone. They accepted the tuple lookup, the conditional loss construction,
the unequal-arity examples and the first-slot obstruction. They found
the one-normal-side case plausible and asked for a separate cancellation
lemma. They reserved judgment on the longer constructions, in particular
the witness H and the restoration argument for the embedding.

The [revision](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/commit/42839155b473a9f7b486876915cb79b4b942de9e)
states the closed-input and arity-zero boundary on page 1, identifies
the sole free occurrence before reduction on page 2 and separates
rigid cancellation on page 3. Three objections merited closer checks.

* The terms (λx.x)y and y are beta equal but do not have identical
  tagged syntax. The two-substitution step uses literal tree equality
  after joining the untagged reducts. Its proof works for arbitrary
  trees. A tagged normal form may itself contain a redex, since Ω
  reduces to itself. It would be wrong to assume syntactic normality
  of the tagged instances. See [reflectPair](../formal/FrontierResearch/Fixed.lean#L91).
* Arbitrary source programs may already contain eta redexes.
  Compilation translates every application, including those inside
  abstractions. A final argument z becomes the application D z.
  [countCompile](../formal/FrontierResearch/OneEta.lean#L43) gives
  zero on the entire compiled program. The single eta redex is counted
  on the three resulting inputs.
* Reusing X as the probe can fail. But a fixed translation T gives the
  exact inverse image of every encoded set, so equal encoded sets have
  equal original sets. It even transfers inclusion. No surjectivity or
  equality of the two sets is needed.

For the direct witness, [separate](../formal/FrontierResearch/Trace.lean#L382)
proves persistence and protection under parallel reductions.
[witness](../formal/FrontierResearch/Plotkin.lean#L149) supplies the
closed agreements in the stream construction. The [embedding review](probes.md)
covers the separate narrow reduction and conservation proofs behind
Theorem 3. These readings and the kernel checks are distinct evidence.

The paper reader then checked 4283915. They accepted reflection on
arbitrary syntax, the count of internal eta redexes and the inverse-image
implication. They accepted the scoped result subject to the formal replay.
For their last two presentation points, literal syntax here always allows
renaming bound variables, as on page 1. On page 3, cancel the rightmost
argument, then the next and then the first. Each shorter operator is still
rigid because appending one argument to a rigid head preserves rigidity.
The reader made no claim of a solution to every reading of the sheet.
