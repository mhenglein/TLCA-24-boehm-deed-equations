# Independent readings for version 1.1.0

13 December 2026 · [Q002](../research/questions/Q002.md) · [A008](../research/approaches/A008.md) · [Paper](../output/pdf/tlca24.pdf) · [Evidence](../results/README.md)

This is the integrator's record of read-only Codex reviews in fresh contexts. The paper and the formal sources had different readers. The mathematical readers were asked to reconstruct the argument from the original question and paper without consulting Lean. These were internal reviews. We claim no external peer review.

## First mathematical reading

The reader accepted the deduction of [C016](../research/claims/C016.md) from the finite closing lemma. Start with a candidate solving only the first original equation. Substitute it in the four bodies and freshen the remaining variables. A closed tuple preserving the equality pattern makes one encoded equation true and the other false. This proves the contrapositive for inclusion. The fixed first entry example does not refute it.

The reader withheld acceptance of the [first paper draft](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/blob/d6c883cc8f3f834ce82c037665a109c4eaba7cbf/paper/tlca24.tex). In particular a passive stack can reduce to a lambda, so inspecting the outer form of a presenting term would not determine the syntax it presents. The reader requested a proof of uniqueness, explicit control of the stack capacity and a clearer induction under binders.

### Response in the [revised proof](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/blob/515b9ce9cd56b0daaa0788275c4c3c3fe5c1b41a/paper/tlca24.tex)

1. **Classification comes first.** Appendix G uses the two openings on the syntax. A classifier operates on presentations by their equations alone. At a neutral term with p arguments, appending one spare leaves k-p slots before the continuation. This includes p = 0 and p = k. Rank decreases on recursive calls and doubling the depth bound at each decrease gives sufficient capacity.
2. **Uniqueness follows.** Prescribe K and J to two different syntaxes. If their presentations were beta equal, congruence would equate distinct normal forms. The new [presentationUnique](../formal/FrontierResearch/Discriminate.lean#L98) makes this argument explicit. It replaces the longer special case in [realize](../formal/FrontierResearch/Machine.lean#L81).
3. **Keys and local variables.** Appendix H specifies the surrounding binders, capture avoidance and equality of keys modulo alpha. The translation retains every occurrence of a surrounding local. In a recorded argument a retained application of an active symbol to its first argument needs a local bound inside that recorded argument. Replacing that local by a spare forces a passive response.
4. **No circular step.** The classifier works on every presentation before the states are built. Each state acts passively on both spares. Induction on the subterm then justifies every inspection on a smaller argument with a free spare. Only then do the table equations follow. The labels stay fixed when replacing representatives by states.
5. **Scope.** Theorem 3 states the full assumptions. Page 4 explains cancellation at a fresh variable. Appendix F allows different head arities for the bodies and handles the unary table explicitly. Arity zero, open inputs, different arities and witness reuse are outside the conclusion.

### Second reading and direct proof

After the first revision the reader accepted the scope, unary case, root arities, cancellation, local variables and keys. The reader still considered the argument from classification to uniqueness circular and requested an independent derivation. The formal reader accepted the order in Lean. The integrator found no use of uniqueness in the construction of the classifier. A classifier is a closed term satisfying equations for every presentation. One can state and prove those equations without first defining a function from presentations back to syntax.

[Expanded Appendix G](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/blob/29dd0b1ffe0388fc23031e57ff664ab65912274e/paper/tlca24.tex) gives an independent argument on pages 11-12. Equation (2) is derived by counting the stored arguments. First choose constant projection outputs to recover the arity. Then choose the identity to recover the stack. Repeated projections give the tag and beta equal presentations of corresponding children. Induction on rank and inversion of the two openings recover the entire syntax. Only then does the paper construct the classifier. Equation (2) also distinguishes states directly on page 13. Lean retains the independently checked shorter derivation of the same uniqueness conclusion.

The first mathematical reader accepted the revised ordinary proof after checking (2), the capacity bound, the separate uniqueness induction and the p = 0 application to states. No substantive objection remained. For clarity, the constant handler in that induction is the function λs.πᵣ with πᵣ the projection at position r among k+1 choices. The classifiers for children use the smaller rank bound.

### Additional fresh reading

A separate mathematical reader checked the original sheet and Coda before reconstructing the [intermediate draft](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/blob/6be5d025814903e1995fef9c7e628453832f0430/paper/tlca24.tex) without Lean. The reader asked for an explicit capacity proof, the two inductions, disjoint symbols and the general table. The rank step on page 12 uses $(2b)2^{h-1}=b2^h$. The [revised pages 10 and 13](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/blob/41ae65dabf28e9fcc9faea24acbfe9a0c14af063/output/pdf/tlca24.pdf) specify the general decoder table and fresh symbols. They distinguish presenting subterms of keys from evaluating the full translation after the table equations hold.

The reader suggested using the identity decoder when m = 1. This does not work for every marker. For example, the marker K is admissible, yet I K gives K, different from the only unary projection I. A constant probe returning X suffices for closed X. Page 10 also allows a closed replacement for open X via the finite lemma.

On rereading the revised Appendices F-H, the additional reader accepted the two inductions, the bound, the treatment of fresh symbols and both arity boundaries. Both readers requested explicit constant handlers. The [last clarification](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/commit/4970bf2514214ba12aef4bd215b1fc20f716cb68) gives the formula and the reconstruction from leaves to root. The integrator checked the exact diff and the rendered page. Only page 12 changed.

## Source and Lean review

The formal reader compared [the sheet](https://tlca.di.unito.it/opltlca/problem24.pdf), [the Coda, p. 27](https://www.cs.ru.nl/~henk/CBM.v2.pdf#page=27) and the [Lean sources](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/tree/27c1b5c6c1685e0a78273d72af9b17590d51ed2c/formal). The paper commit left those sources unchanged. The review was static. The reader did not rerun the build.

- The sheet is broader. The Coda motivates closed inputs and a common prefix. The extra eta restriction belongs to Q002. [CleanInput](../formal/FrontierResearch/Finite.lean#L55) checks the whole wrapped term. [Input](../formal/FrontierResearch/Normal.lean#L13) enforces a scoped neutral normal body. [noZero](../formal/FrontierResearch/Normal.lean#L46) excludes arity zero for closed inputs of this form.
- The reader found no circularity in the inspection, realization or translation proofs. [profile](../formal/FrontierResearch/Finite.lean#L68) obtains one closed probe for a finite family at each candidate. [four](../formal/FrontierResearch/Finite.lean#L77) uses the same probe for both equations. [binary](../formal/FrontierResearch/Finite.lean#L100) gives the two-slot statement for closed candidates. [recovery](../formal/FrontierResearch/Finite.lean#L90) allows even open candidates. There is no single probe asserted to work for every candidate.

The reader asked for two corrections before release.

1. The paper defines the encoded set with the raw code. [inclusion](../formal/FrontierResearch/Finite.lean#L123) uses normalized codes. [codes](../formal/FrontierResearch/Finite.lean#L107) proves the exact equivalence by beta congruence for every probe. The revision states this on page 1 and links both declarations. This clarification needed no change to the statement of inclusion.
2. The proof and paper commits still had the earlier status and receipts. The [state](../STATE.md), [Q002](../research/questions/Q002.md), [approach](../research/approaches/A008.md), [proof guide](../formal/README.md), [index](../research/INDEX.md) and [evidence](../results/README.md) now distinguish this result from version 1.0.0.

The formal reader separately reviewed [the follow-up change](https://github.com/mhenglein/TLCA-24-boehm-deed-equations/commit/c324982a6374c3d7a452564c0117bb84e23b93ec). The reader accepted the implication from classification to uniqueness, including its use at rank and depth zero in [Machine.realize](../formal/FrontierResearch/Machine.lean#L114). The previous 378 axiom sets match. The additional result uses only propext, Classical.choice and Quot.sound.

## Counterexample attempt and verification

An independent attack tried to hide an eta expansion behind a term forced to be the identity. The [closed counterexample to that attack](../notes/2026-12-13-diagram.md#rejected-approach) shows why arbitrary first entries matter. Recomputing it, the integrator obtained the distinct normal forms λyz.z I and λyz.z J. That failed attack is separate from the proof.

The integrator checked the quantifier order, the reversed de Bruijn slot order, the fresh tail and the conversion between raw and normalized codes. [strict](../formal/FrontierResearch/Boundary.lean#L10) checks proper encoded inclusion with a shared original solution. [mustMove](../formal/FrontierResearch/Boundary.lean#L49) shows that one cannot require the first entry of the separating probe to equal the candidate. The modular build and fresh replay passed for 379 audited entries. The standalone file passed separately. [Receipts and scope](../results/README.md).


## Outcome

Accepted for C014-C016 and Q002 under the stated beta-only hypotheses. The earlier objections and their resolutions are recorded above. No unresolved proof obligation remains in that scope. The classifier requires the given bounds and eta-free syntax. The finite pattern result uses classical choice. Neither the proof nor these reviews claim a decision procedure, external priority or a unique interpretation of the koan.
